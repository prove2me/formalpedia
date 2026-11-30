-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.isUnit_uIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:47:48.174854+00:00
-- url     : https://prove2.me/submissions/fec4820d-f7a6-4363-94b5-a1b03f40d413

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_be.hex_ca.Thm_GlobalTheory_Amp_NCoord_det_upper
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Amp_UEmb_det_upper
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_Amp_UEmb_uEmb_mul
import Theorems.hex_73.hex_1e.Thm_GlobalTheory_Amp_UEmb_uEmb_one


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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (β : Fin r → ℕ) (x : UTin β → ℂ) : IsUnit (uEmb k r (upperIn β x)).det := by
  have hd : IsUnit (upperIn β x).det := by rw [upperIn, UEmb.det_upper]; exact isUnit_one
  exact Matrix.isUnit_det_of_left_inverse (B := uEmb k r (upperIn β x)⁻¹)
    (by rw [← UEmb.uEmb_mul, Matrix.nonsing_inv_mul _ hd, UEmb.uEmb_one])
end GlobalTheory.Amp.StabHaar
