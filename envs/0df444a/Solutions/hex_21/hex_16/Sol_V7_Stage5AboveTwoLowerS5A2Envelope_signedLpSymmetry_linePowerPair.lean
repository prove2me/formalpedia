-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_linePowerPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:51:18.77702+00:00
-- url     : https://prove2.me/submissions/a216fbc8-cbfa-4f38-93ac-7c61e2ebbaea

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_b3.hex_d0.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_lpPower
import Theorems.hex_d4.hex_1a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_hasDerivAt_lpPower_line
import Theorems.hex_a1.hex_29.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_Q_add
import Theorems.hex_b8.hex_36.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_Q_smul


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (x h : Point d) :
    O3.Stage2RouteA.linePowerPair p (Q x) (Q h) =
      O3.Stage2RouteA.linePowerPair p x h := by
  funext t
  have hfun : (fun s : ℝ ↦ O3.lpPower p (Q x + s • Q h)) =
      (fun s : ℝ ↦ O3.lpPower p (x + s • h)) := by
    funext s
    have hQs : Q (x + s • h) = Q x + s • Q h := by
      rw [signedLpSymmetry_Q_add hsym, signedLpSymmetry_Q_smul hsym]
    rw [← hQs]
    exact signedLpSymmetry_lpPower hp hsym (x + s • h)
  have hleft := hasDerivAt_lpPower_line hp (Q x) (Q h) t
  have hright := hasDerivAt_lpPower_line hp x h t
  rw [hfun] at hleft
  have heq := hleft.unique hright
  exact (mul_left_cancel₀ (by linarith : p ≠ 0)) heq
end V7.Stage5AboveTwoLowerS5A2Envelope
