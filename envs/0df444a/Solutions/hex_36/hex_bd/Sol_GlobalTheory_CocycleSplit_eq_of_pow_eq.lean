-- Prove2me | solution 1 for GlobalTheory.CocycleSplit.eq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:30.324715+00:00
-- url     : https://prove2.me/submissions/6c905962-488a-42d0-bc0e-d441b1dfdafb

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_72.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfTwistedBasis
import Theorems.hex_d4.hex_f1.Thm_GlobalTheory_CocycleSplit_pow_eq_of_sub_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CocycleSplit
variable {B : Type} [CommRing B] {I : Ideal B}
namespace GlobalTheory.CocycleSplit
theorem _root_.solution (hI : I ^ 2 = ⊥) {N : ℕ} (hN : IsUnit (N : B)) {u v : B} (hu : u - 1 ∈ I)
    (hv : v - 1 ∈ I) (h : u ^ N = v ^ N) : u = v := by
  rw [pow_eq_of_sub_one_mem hI hu N, pow_eq_of_sub_one_mem hI hv N] at h
  have h3 : (N : B) * (u - 1) = N * (v - 1) := add_left_cancel h
  have h4 := hN.mul_left_cancel h3
  linear_combination h4
end GlobalTheory.CocycleSplit
