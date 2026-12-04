-- Prove2me | solution 1 for GlobalTheory.SgGlob.KtopLoc_not_last_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:21:33.042751+00:00
-- url     : https://prove2.me/submissions/b61b912e-14b5-4ae9-8b3b-3c627e2f2fd7

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace GlobalTheory.SgGlob
theorem _root_.solution (M : Model F E) (τ : E) {r : ℕ} {w w' : Pt E (r + 1)} (h : ¬ LastOne w)
    (h' : ¬ LastOne w') : KtopLoc M τ w w' = dLoc M τ w * M.Kk (r + 1) w w' * conj (dLoc M τ w') := by
  unfold KtopLoc
  rw [dif_neg h, if_neg h']
end GlobalTheory.SgGlob
