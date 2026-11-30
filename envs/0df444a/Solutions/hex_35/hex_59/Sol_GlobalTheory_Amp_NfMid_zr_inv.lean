-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.zr_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:57:18.975508+00:00
-- url     : https://prove2.me/submissions/d855b431-3dcc-4e6c-8199-a0195cbbd85f

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_f4.hex_d2.Thm_GlobalTheory_Amp_NfMid_herm_star
import Theorems.hex_f3.hex_84.Thm_GlobalTheory_Amp_NfMid_herm_adj
import Theorems.hex_43.hex_52.Thm_GlobalTheory_Amp_NfMid_zr_eq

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
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) : Zr k r g⁻¹ = (Zr k r g)ᴴ := by
  ext a b
  rw [conjTranspose_apply, zr_eq, zr_eq, herm_adj hg, ← herm_star]
end GlobalTheory.Amp.NfMid
