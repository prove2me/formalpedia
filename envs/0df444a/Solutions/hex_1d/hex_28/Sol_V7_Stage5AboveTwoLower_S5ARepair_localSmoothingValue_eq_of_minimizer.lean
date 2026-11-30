-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.localSmoothingValue_eq_of_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:00:39.330935+00:00
-- url     : https://prove2.me/submissions/4c0ef5f8-3e98-416b-98ae-6ebd9f010e1a

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution
    (kernel : SmoothingKernelData p d) (chi : ℝ) (ell : Point d → ℝ)
    (x v : Point d) (hv : IsInfimalMinimizer kernel chi ell x v) :
    localSmoothingValue kernel chi ell x = smoothingCost kernel chi ell x v := by
  unfold localSmoothingValue
  let values : Set ℝ := {a : ℝ | ∃ w : Point d,
    a = ell (x + w) + chi * kernel.phi ((1 / chi) • w)}
  have hleast : IsLeast values (smoothingCost kernel chi ell x v) := by
    constructor
    · exact ⟨v, rfl⟩
    · intro a ha
      rcases ha with ⟨w, rfl⟩
      exact hv w
  change sInf values = smoothingCost kernel chi ell x v
  exact hleast.csInf_eq
end V7.Stage5AboveTwoLower.S5ARepair
