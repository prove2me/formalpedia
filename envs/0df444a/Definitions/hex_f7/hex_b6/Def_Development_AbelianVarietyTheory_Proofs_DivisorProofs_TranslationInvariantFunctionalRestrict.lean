-- Prove2me | Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:32:23.730326+00:00
-- url     : https://prove2.me/theorems/f7b6bdbb-c09a-5c6a-829b-5781e17650f7
-- title:
--   Translation Invariant Functional Restrict
-- statement:
--   Definitions and structural lemmas for Translation Invariant Functional Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ArchSch
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace GlobalTheory.SchwartzHadamard
section Param
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
def dSnd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × Y → E) : ℝ × Y → (Y →L[ℝ] E) :=
  fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ Y)
end Param
section Box
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
end Box
section Main
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
end Main
end GlobalTheory.SchwartzHadamard


