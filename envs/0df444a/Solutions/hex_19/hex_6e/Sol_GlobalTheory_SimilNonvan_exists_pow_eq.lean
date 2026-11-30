-- Prove2me | solution 1 for GlobalTheory.SimilNonvan.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:02.473843+00:00
-- url     : https://prove2.me/submissions/0b0ca94a-8f36-499c-a6ba-d6e9f4c13977

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_18.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointThetaPullbacksIsUnit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilNonvan
variable {K : Type} [Field K] [IsAlgClosed K]
namespace GlobalTheory.SimilNonvan
theorem _root_.solution (hM : Out.MulNSt) (x : KeyIn K) {n : ℕ} (hn : n ≠ 0) (a : Pt x) : ∃ b : Pt x, b ^ n = a := by
  obtain ⟨hfin, -, hsurj, -, -⟩ := hM _ x.P n (Nat.pos_of_ne_zero hn)
  obtain ⟨u, hu⟩ := ReciprocityTheory.ChartRestriction.G.H1.SectionDivision.exists_section (k := K) (pullback.snd (Out.mulA x.P.A n).left a.left)
  have hb : (u ≫ pullback.fst (Out.mulA x.P.A n).left a.left) ≫ (Out.mulA x.P.A n).left = a.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hu]
    exact Category.id_comp _
  have hw : (u ≫ pullback.fst (Out.mulA x.P.A n).left a.left) ≫ x.P.A.hom = (𝟙_ (Over (Sp K))).hom := by
    rw [← Over.w (Out.mulA x.P.A n), ← Category.assoc, hb]
    exact Over.w a
  refine ⟨Over.homMk _ hw, ?_⟩
  have e : ∀ b : Pt x, b ^ n = b ≫ Out.mulA x.P.A n := fun b =>
    (congrArg (· ^ n) (Category.comp_id b).symm).trans (MonObj.comp_pow (𝟙 x.P.A) n b).symm
  rw [e]
  exact Over.OverMorphism.ext hb
end GlobalTheory.SimilNonvan
