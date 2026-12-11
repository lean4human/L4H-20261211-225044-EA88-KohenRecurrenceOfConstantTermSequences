# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kohen’s question on recurrence of constant-term sequences

## Original statement

    Classify the sequences $(b_n)_{n\ge 0}$ in the assumptions according to whether they are recurrent. The Lean target states the classification as the equivalence between recurrence and $b_n=0$ for every $n\ge 0$.
    
    Here recurrence means that every occurrence of a finite contiguous word has another occurrence at a strictly later starting index. Explicitly, for every starting index $i\ge 0$ and word length $\ell\ge 0$, there must be a shift $j>0$ such that
    $$b_{i+k}=b_{i+j+k}\qquad\text{for every }0\le k<\ell.$$

## Source or original work

    Nadav Kohen, A Linear Representation for Constant Term Sequences modulo Prime Powers with Applications to Uniform Recurrence, Journal of Integer Sequences, volume twenty-nine (2026), article twenty-six dot four dot two. Section Four, Question Twenty, page twelve. Recurrence is defined on page eleven in Definition Eighteen.

## Definitions and assumptions

    Let $p$ be an arbitrary prime and let $P$ and $Q$ be Laurent polynomials with integer coefficients in the same finite number of variables. Write $\operatorname{ct}[R]$ for the coefficient of the monomial with all exponents zero. Assume $\operatorname{ct}[P^n]\equiv 0\pmod p$ for every integer $n>0$. Define $b_n=\operatorname{ct}[P^nQ]\bmod p$ for every integer $n\ge 0$.
