-- Prove2me | solution 1 for GlobalTheory.SS.ArcInf.Red.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:39:31.777084+00:00
-- url     : https://prove2.me/submissions/677a6ecd-eff8-4b2d-9e6c-af0f45ced983

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b2.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LawsChart
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgOverHomSurjective
import Definitions.hex_73.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineUnitChartSmoothGroupSchemeStatement
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasicOpenFactorFieldPointAffineOpenStatement
import Definitions.hex_00.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcQuotientTwoVariableCoordsStatement
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SubstTwoVariablesIdentitiesStatement
import Definitions.hex_90.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLeadingQuotientWeightedArcsStatement
import Definitions.hex_c2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfinitePowCharEqOneOfAdditiveFamilyStatement
import Definitions.hex_2a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOneParameterSubgroupOfRationalFamilyStatement
import Definitions.hex_e4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcExtendsOfRegularSecondAxisStatement
import Definitions.hex_4c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesGenericRelationChainStatement
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedOrderSlopeComparisonStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Theorems.hex_27.hex_9d.Thm_GlobalTheory_SS_ArcInf_algOverHom_left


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
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ArcInf
variable {k : Type} [Field k]
variable {G : Over (Sp k)}
namespace GlobalTheory.SS.ArcInf
namespace Red
theorem _root_.solution (hG : IsSeparated G.hom) {x : algOver k (FractionRing (PowerSeries k)) ⟶ G}
    {c c' : algOver k k ⟶ G} (h : Red x c) (h' : Red x c') : c = c' := by
  obtain ⟨b, h1, rfl⟩ := h
  obtain ⟨b', h2, rfl⟩ := h'
  have hd : IsDominant (algOverHom (toK k)).left := by
    rw [algOverHom_left]
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 ?_⟩
    intro x hx
    have : x = 0 := toK_injective (hx.trans (map_zero _).symm)
    simp [this]
  have hr : IsReduced (algOver k (PowerSeries k)).left := inferInstanceAs (IsReduced (Sp (PowerSeries k)))
  have : b = b' := by
    ext1
    refine ext_of_isDominant_of_isSeparated G.hom ?_ (algOverHom (toK k)).left ?_
    · rw [Over.w, Over.w]
    · rw [← Over.comp_left, ← Over.comp_left, h1, h2]
  rw [this]
end Red
end GlobalTheory.SS.ArcInf
