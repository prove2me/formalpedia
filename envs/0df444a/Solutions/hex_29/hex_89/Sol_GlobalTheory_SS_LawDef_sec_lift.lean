-- Prove2me | solution 1 for GlobalTheory.SS.LawDef.sec_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T20:42:42.966043+00:00
-- url     : https://prove2.me/submissions/2f728914-32d5-494a-b721-649abe5c2037

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_cf.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenImmersionSpMapOfIsDiscreteValuationRing
import Definitions.hex_3e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelMapGenericallyOpenImmersionCalculusStatement
import Definitions.hex_54.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TranslationBySection
import Definitions.hex_bd.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelGroupLawDefinedAtTranslate
import Theorems.hex_4d.hex_e1.Thm_GlobalTheory_SS_LawDef_prod_j_fst
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_SS_LawDef_prod_j_snd
import Theorems.hex_4d.hex_21.Thm_GlobalTheory_SS_LawDef_prod_ext
import Theorems.hex_2e.hex_df.Thm_GlobalTheory_SS_SectionTranslation_prod_j_fst
import Theorems.hex_13.hex_bd.Thm_GlobalTheory_SS_SectionTranslation_prod_j_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.LawDef
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K] {A A' A'' : Over (Sp K)}
namespace GlobalTheory.SS.LawDef
theorem _root_.solution {M : Model R A} {N : Model R A'} {p : 𝟙_ (Over (Sp K)) ⟶ A} {q : 𝟙_ (Over (Sp K)) ⟶ A'}
    {s : 𝟙_ (Over (Sp R)) ⟶ M.Y} {t : 𝟙_ (Over (Sp R)) ⟶ N.Y} (h : Sec M p s) (h' : Sec N q t) :
    Sec (M.prod N) (lift p q) (lift s t) := by
  apply prod_ext
  · rw [Category.assoc, Category.assoc, prod_j_fst, ← Over.comp_left_assoc, lift_fst, ← Over.comp_left, lift_fst]
    exact h
  · rw [Category.assoc, Category.assoc, prod_j_snd, ← Over.comp_left_assoc, lift_snd, ← Over.comp_left, lift_snd]
    exact h'
end GlobalTheory.SS.LawDef
