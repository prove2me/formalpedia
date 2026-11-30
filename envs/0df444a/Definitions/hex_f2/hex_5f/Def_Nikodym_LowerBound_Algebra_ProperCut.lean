-- Prove2me | Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
-- name    : Nikodym_LowerBound_Algebra_ProperCut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:33:39.939852+00:00
-- url     : https://prove2.me/theorems/f25f3f4d-f108-5c19-83f8-0d89607d31bb
-- title:
--   Proper Cut
-- statement:
--   Definitions and structural lemmas for Proper Cut, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ProperCut.lean

import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Polynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
structure DegreeFacts (K : Type*) [Field K] (d : ℕ) : Prop where
  /-- Blueprint A04′: `natDegree (affineHilbertPoly I) = quotDim I` for a prime `I`. -/
  natDegree_affineHilbertPoly : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime →
    (affineHilbertPoly I).natDegree = quotDim I
  /-- Blueprint A04′: `leadingCoeff (affineHilbertPoly I) = degree I / (quotDim I)!` for a prime
  `I`. -/
  leadingCoeff_affineHilbertPoly : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime →
    (affineHilbertPoly I).leadingCoeff = (degree I : ℚ) / (quotDim I).factorial
  /-- Blueprint A04′: `0 < degree I` for a prime `I`. -/
  degree_pos : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → 0 < degree I
end Nikodym.LowerBound


