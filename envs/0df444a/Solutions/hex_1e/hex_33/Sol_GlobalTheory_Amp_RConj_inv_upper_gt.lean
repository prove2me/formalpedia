-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.inv_upper_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:47:55.9766+00:00
-- url     : https://prove2.me/submissions/d318eefb-b3de-477a-a3e6-437263b67c6a

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_Amp_RConj_isUnit_upper
import Theorems.hex_8d.hex_c1.Thm_GlobalTheory_Amp_RConj_inv_zero_of
import Theorems.hex_cd.hex_7e.Thm_GlobalTheory_Amp_USplit_upper_of_gt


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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution (x : UT r → ℂ) {a b : Fin r} (h : b < a) : (upper x)⁻¹ a b = 0 := by
  refine inv_zero_of (fun c : Fin r => c) (upper x) (isUnit_upper x) ?_ h
  intro a' b' hlt
  exact upper_of_gt x hlt
end GlobalTheory.Amp.RConj
