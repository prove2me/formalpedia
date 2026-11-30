-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.pf_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:30.178925+00:00
-- url     : https://prove2.me/submissions/d99b12f0-12fb-433e-94bf-9423fc17de5f

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_c9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwoModelsCommonCoverCompare
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {X Y Z : Scheme.{0}} (s : X ⟶ Z) (t : Y ⟶ Z) (Φ : X ≅ X) (hΦ : Φ.hom ≫ s = s) :
    ∃ Ψ : pullback s t ≅ pullback s t, Ψ.hom ≫ pullback.fst s t = pullback.fst s t ≫ Φ.hom ∧
      Ψ.hom ≫ pullback.snd s t = pullback.snd s t := by
  have hΦ' : Φ.inv ≫ s = s := by rw [Iso.inv_comp_eq, hΦ]
  refine ⟨⟨pullback.lift (pullback.fst _ _ ≫ Φ.hom) (pullback.snd _ _) (by rw [Category.assoc, hΦ, pullback.condition]),
    pullback.lift (pullback.fst _ _ ≫ Φ.inv) (pullback.snd _ _) (by rw [Category.assoc, hΦ', pullback.condition]),
    ?_, ?_⟩, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩ <;> apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, Iso.hom_inv_id,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]
end PositivityTheory.UnitarySelfGeneration
