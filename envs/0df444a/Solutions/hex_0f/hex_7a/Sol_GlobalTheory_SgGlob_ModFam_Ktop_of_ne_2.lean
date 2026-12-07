-- Prove2me | solution 2 for GlobalTheory.SgGlob.ModFam.Ktop_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:57.643877+00:00
-- url     : https://prove2.me/submissions/5cb5da77-6a99-4559-9e18-d8f7ba9c416d

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_98.hex_6f.Thm_GlobalTheory_SgGlob_ModFam_nonempty_place
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_SgGlob_ModFam_KtopLoc_ptMod_last_one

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
open GlobalTheory.SgGlob.ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
namespace GlobalTheory.SgGlob.ModFam
theorem _root_.solution (r : ℕ) (T T' : F) {w w' : Pt E (r + 1)} {h h' : Pt E r} {t t' : Eˣ}
    (hw : w.blocks = h.blocks ++ [(t, 1)]) (hw' : w'.blocks = h'.blocks ++ [(t', 1)]) (hne : t ≠ t') :
    X.Ktop r T T' w w' = 0 := by
  obtain ⟨p⟩ := nonempty_place (F := F)
  exact if_pos ⟨p, by rw [X.KtopLoc_ptMod_last_one r p _ hw hw', if_neg hne]⟩
end GlobalTheory.SgGlob.ModFam
