-- Prove2me | Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
-- name    : Nikodym_LowerBound_Grid_Reduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:06:07.455712+00:00
-- url     : https://prove2.me/theorems/e5c59468-98d9-5987-8ead-ad54fa8bbc12
-- title:
--   Reduction
-- statement:
--   Definitions and structural lemmas for Reduction, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
section GridIdeal
variable {K : Type*} [Field K] {d : ℕ}
noncomputable def Z (g : Fin d → Polynomial K) (i : Fin d) : MvPolynomial (Fin d) K :=
  Polynomial.aeval (X i) (g i)
noncomputable def gridIdeal (g : Fin d → Polynomial K) : Ideal (MvPolynomial (Fin d) K) :=
  Ideal.span (Set.range (Z g))
variable {g : Fin d → Polynomial K} {q : ℕ}
end GridIdeal
section Grid
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}
noncomputable def gridPoly : Polynomial K :=
  ∏ a : F, (Polynomial.X - Polynomial.C (algebraMap F K a))
variable {F}
end Grid
end Nikodym.LowerBound


