-- Prove2me | Definitions.hex_66.hex_4f.Def_ExpAssortNest_GeneralPosition
-- name    : ExpAssortNest_GeneralPosition
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:21:29.513835+00:00
-- url     : https://prove2.me/theorems/664f48cb-aece-5c8d-88ee-417ad7679848
-- title:
--   Assumption 4 — general position of the multipliers
-- statement:
--   Assumption 4 (General Position), relative to a family $F$ of experimental assortments: for all $S\in F$ and nests $N\neq N'$ with $\emptyset\neq N\cap S\neq N$ and $\emptyset\neq N'\cap S\neq N'$, $\mathrm{Mult}(N,S)\neq\mathrm{Mult}(N',S)$. The paper's assumption is the case $F=$ `design σ`.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Assumption 4, p. 12

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor

namespace ExpAssortNest

/-!
# Assumption 4 (General Position)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Assumption 4, p. 12: for all `S ∈ S` and two different nests `N ≠ N'`
with `∅ ≠ N ∩ S ≠ N` and `∅ ≠ N' ∩ S ≠ N'`, `Mult(N, S) ≠ Mult(N', S)`.

**Formalization Note.** The family of experimental assortments is a parameter `F`; for the
paper's assumption take `F = design σ`. The paper's cross-references print it as "Theorem 4".
-/

namespace NestedLogit

variable {n : ℕ}

/-- Assumption 4 relative to a family `F` of experimental assortments. -/
def GeneralPosition (M : NestedLogit n) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ F, ∀ N ∈ M.P.parts, ∀ N' ∈ M.P.parts, N ≠ N' →
    (N ∩ S).Nonempty → N ∩ S ≠ N → (N' ∩ S).Nonempty → N' ∩ S ≠ N' →
      M.mult N S ≠ M.mult N' S

end NestedLogit

end ExpAssortNest


