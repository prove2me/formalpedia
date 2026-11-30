-- Prove2me | solution 1 for GlobalTheory.SmallJets.exists_unit_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:51.148823+00:00
-- url     : https://prove2.me/submissions/753ef22e-72aa-49d4-b23b-d8e2149aa0c9

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
namespace GlobalTheory.SmallJets
theorem _root_.solution {S A X : Type} [CommRing S] [CommRing A] [AddCommGroup X] (f : S →+* A) (v : X → Aˣ)
    (hv : ∀ a b, ∃ u : Sˣ, (v (a + b) : A) * f u = v a * v b) {r : ℕ} (b : Fin r → X) (e : Fin r → ℕ) :
    ∃ u : Sˣ, (v (∑ j, e j • b j) : A) * f u = ∏ j, (v (b j) : A) ^ e j := by
  let H : Subgroup Aˣ := (Units.map f.toMonoidHom).range
  let θ : X →+ Additive (Aˣ ⧸ H) := AddMonoidHom.mk' (fun χ => Additive.ofMul (QuotientGroup.mk' H (v χ))) fun a b => by
    obtain ⟨u, hu⟩ := hv a b
    rw [← ofMul_mul, ← map_mul]
    refine congrArg Additive.ofMul (QuotientGroup.eq.2 ⟨u, eq_inv_mul_of_mul_eq (Units.ext hu)⟩)
  have h : QuotientGroup.mk' H (v (∑ j, e j • b j)) = QuotientGroup.mk' H (∏ j, v (b j) ^ e j) := by
    show Additive.toMul (θ (∑ j, e j • b j)) = _
    rw [map_sum, toMul_sum, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_nsmul, toMul_nsmul, map_pow]
    rfl
  obtain ⟨u, hu⟩ := QuotientGroup.eq.1 h
  refine ⟨u, ?_⟩
  have := congrArg Units.val (mul_eq_of_eq_inv_mul hu)
  simpa using this
end GlobalTheory.SmallJets
