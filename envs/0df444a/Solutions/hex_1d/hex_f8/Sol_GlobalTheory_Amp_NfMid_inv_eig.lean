-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.inv_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:36:40.042131+00:00
-- url     : https://prove2.me/submissions/6055fa49-6d19-419e-94fd-4282dec79851

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_da.hex_2c.Thm_GlobalTheory_Amp_NfMid_inv_mul_vec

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
namespace GlobalTheory.Amp.NfMid
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) {c : ℂ} (hc : c ≠ 0) {v w : Fin (2 * r + k + 1) → ℂ}
    (h : g *ᵥ v = c • w) : g⁻¹ *ᵥ w = c⁻¹ • v := by
  have := inv_mul_vec hg v
  rw [h, mulVec_smul] at this
  rw [← this, smul_smul, inv_mul_cancel₀ hc, one_smul]
end GlobalTheory.Amp.NfMid
