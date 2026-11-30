-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.herm_Wb_inv_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:25:22.816584+00:00
-- url     : https://prove2.me/submissions/89f3ca4a-f7ad-4570-a110-0dfeebaba2eb

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_4f.hex_a3.Thm_GlobalTheory_Amp_NfMid_herm_e
import Theorems.hex_e8.hex_74.Thm_GlobalTheory_Amp_NfMid_herm_smul_right
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_Amp_NfMid_inWb_iff
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_Amp_NfMid_herm_Wb_XstJ
import Theorems.hex_1e.hex_c3.Thm_GlobalTheory_Amp_NfMid_isNormal0_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfMid
variable {k r : ℕ}
variable {j : ℕ} {hj : j ≤ r} {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}
namespace GlobalTheory.Amp.NfMid
theorem _root_.solution (h : IsNormal0 k r hj β c z z' g) {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (a : Fin r) :
    herm (Hpk k r) w (g⁻¹ *ᵥ bvec (eI k r a)) = 0 := by
  by_cases ha : a.val < j
  · exact herm_Wb_XstJ hw (h.2.2.2.2.2.1 a ha).1
  · rw [((isNormal0_inv h).2.2.2.2.2.2.1 a (not_lt.1 ha)).1, herm_smul_right, herm_e, ((inWb_iff w).1 hw _).2, mul_zero]
end GlobalTheory.Amp.NfMid
