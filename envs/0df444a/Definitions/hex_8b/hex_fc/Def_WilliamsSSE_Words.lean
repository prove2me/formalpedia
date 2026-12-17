-- Prove2me | Definitions.hex_8b.hex_fc.Def_WilliamsSSE_Words
-- name    : WilliamsSSE_Words
-- status  : Definition
-- author  : @username
-- created : 2026-12-17T12:30:49.950418+00:00
-- url     : https://prove2.me/theorems/8bfc76a8-6673-5aec-9f50-2c9539bafeca
-- title:
--   Finite certificates for strong shift equivalence
-- statement:
--   A word is a finite list of triples $(n,x,y)$, where $n$ is a nonnegative integer and $x,y$ are finite lists of nonnegative integers. At a current square matrix $A$ of order $m$, the triple specifies $R\in\mathbb N^{m\times n}$ and $S\in\mathbb N^{n\times m}$ by reading $x$ and $y$ in row-major order, with zero padding and unused suffixes ignored.
--
--   For a target $B$ and remaining word $w$, validity is determined by
--
--   $$
--   \begin{aligned}
--   \operatorname{Valid}(A,B,[]) &\iff A=B,\\
--   \operatorname{Valid}(A,B,(n,x,y)::w)
--    &\iff A=RS\ \land\ \operatorname{Valid}(SR,B,w).
--   \end{aligned}
--   $$
--
--   Equality includes the order. The empty word therefore certifies equality, even for order zero. This format lets a verifier check each factorization and reconstruct all intermediate matrices.
-- source:
--   K. H. Kim and F. W. Roush, The Williams conjecture is false for irreducible subshifts, Ann. of Math. 149 (1999), https://arxiv.org/pdf/math/9907095, §2, p. 546, definition by elementary factorizations. The triples explicitly encode these factorizations in the row-major convention of QED-E206, https://floration.github.io/QED/#QED-E206.

import Definitions.hex_1e.hex_86.Def_WilliamsSSE_Matrices

set_option autoImplicit false

namespace WilliamsSSE

abbrev Word := List (ℕ × List ℕ × List ℕ)

def ValidWord (A B : Square) : Word → Prop
  | [] => A = B
  | (n, xs, ys) :: rest =>
    let R := rectangle A.1 n xs
    let S := rectangle n A.1 ys
    A.2 = R * S ∧ ValidWord ⟨n, S * R⟩ B rest

end WilliamsSSE


