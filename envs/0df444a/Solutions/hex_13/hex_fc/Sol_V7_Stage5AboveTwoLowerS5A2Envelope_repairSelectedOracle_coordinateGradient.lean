-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedOracle_coordinateGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:48:15.044382+00:00
-- url     : https://prove2.me/submissions/9a9f345b-1145-47f3-8c24-87a167e4a054

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Theorems.hex_6f.hex_40.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_hasFDerivAt_repairSelectedValue
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hlip : IsOneLipschitz p ell) :
    O3.IsCoordinateGradient (repairSelectedOracle p d chi ell).value
      (repairSelectedOracle p d chi ell).gradient := by
  intro x
  have h := hasFDerivAt_repairSelectedValue hp hd hchi ell hconv hlip x
  exact ⟨h.differentiableAt, fun v ↦ by
    rw [h.fderiv]
    exact pairingCLM_apply _ _⟩
end V7.Stage5AboveTwoLowerS5A2Envelope
