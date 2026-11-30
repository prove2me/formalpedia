-- Prove2me | Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
-- name    : Nikodym_LowerBound_Algebra_Degree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:26:26.757458+00:00
-- url     : https://prove2.me/theorems/7a9398ea-f4bd-54dc-a8c2-9b087ceb19eb
-- title:
--   Degree
-- statement:
--   Definitions and structural lemmas for Degree, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
namespace Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
section ComparisonPolynomials
noncomputable def lowerPoly (k : ℕ) {Δ : ℕ} (e : Fin Δ → ℕ) : ℚ[X] :=
  ∑ i, (choosePoly k).comp (X - C (e i : ℚ))
end ComparisonPolynomials
section Bounds
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
end Bounds
end Nikodym.LowerBound


