-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.isNormal0_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:06.951581+00:00
-- url     : https://prove2.me/submissions/6f591bf8-61a9-440f-a5de-504a63991a08

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_dc.hex_ec.Thm_GlobalTheory_Amp_NfMid_unit_det
import Theorems.hex_db.hex_36.Thm_GlobalTheory_Amp_NfMid_inv_mem
import Theorems.hex_1d.hex_f8.Thm_GlobalTheory_Amp_NfMid_inv_eig
import Theorems.hex_35.hex_59.Thm_GlobalTheory_Amp_NfMid_zr_inv
import Theorems.hex_d1.hex_a6.Thm_GlobalTheory_Amp_NfMid_blockAnti_conjTranspose
import Theorems.hex_27.hex_1e.Thm_GlobalTheory_Amp_NfMid_c_ne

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
theorem _root_.solution (h : IsNormal0 k r hj β c z z' g) : IsNormal0 k r hj β c⁻¹ z' z g⁻¹ := by
  have hc := c_ne h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨inv_mem h1, by rw [norm_inv, h2, inv_one], inv_eig h1 hc h3, h4, h5, fun a ha => ?_,
    fun a ha => ⟨inv_eig h1 hc (h7 a ha).1, inv_eig h1 hc (h7 a ha).2⟩, ?_⟩
  · rw [nonsing_inv_nonsing_inv _ (unit_det h1)]
    exact ⟨(h6 a ha).2, (h6 a ha).1⟩
  · rw [zr_inv h1, ← Matrix.conjTranspose_submatrix]
    exact blockAnti_conjTranspose h8
end GlobalTheory.Amp.NfMid
