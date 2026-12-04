-- Prove2me | solution 1 for GlobalTheory.GermValuation.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:09:29.180013+00:00
-- url     : https://prove2.me/submissions/183af823-d948-4614-94a9-b4d8c0371ece

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGe
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroLinearCombinationIntegralSections
import Theorems.hex_91.hex_c5.Thm_GlobalTheory_GermValuation_constantCoeff_of_isSer1
import Theorems.hex_b7.hex_ca.Thm_GlobalTheory_GermValuation_valueAtZero_linearCombination_integral_sections
import Theorems.hex_76.hex_26.Thm_GlobalTheory_GermValuation_valueAtZero_unique_of_stalk_reading
import Theorems.hex_20.hex_bd.Thm_GlobalTheory_GermValuation_exists_unit_frame
import Theorems.hex_85.hex_b1.Thm_GlobalTheory_GermValuation_val_eq_of_approx
import Theorems.hex_ce.hex_90.Thm_GlobalTheory_ExpansionValueZero_exists_coeff
import Theorems.hex_cf.hex_cc.Thm_GlobalTheory_ExpansionValueZero_exists_value
import Theorems.hex_a7.hex_70.Thm_GlobalTheory_ExpansionValueZero_value_sub_sum_mem
import Theorems.hex_da.hex_42.Thm_GlobalTheory_GermExist_isUnit_of_isSer1
import Theorems.hex_d3.hex_12.Thm_GlobalTheory_PhiValue_valueAtZero_of_sectionValue
import Theorems.hex_84.hex_b4.Thm_GlobalTheory_exists_integral_expansions_of_vge
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_fe.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_unit
import Theorems.hex_59.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_valuation_ge_at_zero
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.FamGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermValuation
namespace GlobalTheory.GermValuation
theorem _root_.solution : Laws → Laws4 → TwistBCSpanStatement → JetSer.JetAlgSt → JetSer.RepSt → JetSer.SerSt → JetSer.SerExSt →
    FamGerm.GermExSt → GermValSt := by
  intro hL _ _ halg hrep hser hex hG E _ _ _ H V _ _ _ F _ _ _ _ _ _ y q hq s f hf
  have hU : ⊤ ≤ η[y.t.G].left ⁻¹ᵁ LB.wchart y.P.U.LG.L (fun _ : Fin 1 => 𝟙 y.t.G.left) (fun _ => y.j) :=
    fun z hz => Set.mem_iInter.2 fun _ => y.hj hz
  obtain ⟨l, c, σ, fi, g, ρ, hE, hlin, hρ, hg, hfe⟩ := id hf
  have hρu : IsUnit ρ := GermExist.isUnit_of_isSer1 hrep hser y.hx (Units.isUnit _) hρ
  refine ⟨fun r hr mo => ?_, fun χ x r r' hx hvx hr ho => ?_⟩
  · obtain ⟨gm, hgm⟩ := hG E H V F y q hq
    obtain ⟨l', c', σ', fi', hc', hE', hlin'⟩ := exists_integral_expansions_of_vge hL V y.ϖ y.hϖ y.P.D _ y.t.G y.P.U
      y.Q y.hQ F y.v y.hv q hq s r hr
    choose S hS using fun i => ((hex V y.t.G y.d y.x y.hx).1 _ hU ((σ' i).f (fun _ => y.j))).exists
    obtain ⟨w, hw⟩ := hρu.pow q
    have hf' : y.Germ q s (∑ i, MvPowerSeries.C (c' i) *
        MvPowerSeries.map (TWO.algVF (V := V) (F := F)) (S i * (w⁻¹).val)) :=
      ⟨l', c', σ', fi', fun i => S i * (w⁻¹).val, ρ, hE', hlin', hρ,
        fun i => ⟨S i, hS i, by rw [← hw, Units.inv_mul_cancel_right]⟩, rfl⟩
    rw [(hgm s f).1 hf, ← (hgm s _).1 hf', map_sum]
    refine y.v.map_le_sum fun i _ => ?_
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, AddValuation.map_mul]
    exact (hc' i).trans (le_add_of_nonneg_right (GC.v_alg_nonneg y.hϖ y.hv _))
  · choose a ha using fun i α => ExpansionValueZero.exists_value y.P.D.toPre q α (fi i α)
    choose x₀ hx₀ using fun i => ExpansionValueZero.exists_coeff (A := V) y.P.U.LG.isLB (σ i) (eSec y.t.G)
      (GeneratorPullback.powGen y.P.U.LG.L _ _ y.P.U.LG.rig q) (powGen_isGen _ _ _ _ y.P.U.LG.rigGen q) (fun W _ f => by simp)
    have hx₁ : ∀ i (Z : Scheme.{0}) (r : Z ⟶ Sp V) (z : Z) (J), Good y.P.U.LG.L z J →
        sval (σ i) (r ≫ eSec y.t.G) z J = cst r z (x₀ i) * (val (L := y.P.U.LG.L) y.P.U.LG.rig r z J ^ q).val :=
      fun i Z r z J hJ => (hx₀ i Z r z J hJ).trans (by rw [val_pow])
    obtain ⟨u, hu⟩ := exists_unit_frame y.P.U.LG y.j _ rfl y.hj
    obtain ⟨w, hw⟩ := hρu.map (MvPowerSeries.constantCoeff (R := V))
    have hgi : ∀ i, MvPowerSeries.constantCoeff (g i) = x₀ i * ((u * w⁻¹) ^ q).val := fun i => by
      obtain ⟨S, hS, hgS⟩ := hg i
      have e₁ := (constantCoeff_of_isSer1 halg hrep y.hx _ rfl hU hS).trans (hu q (σ i) (x₀ i) (hx₁ i))
      rw [← hgS, map_mul, map_pow, ← hw, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at e₁
      rw [mul_pow, Units.val_mul, ← _root_.mul_assoc, ← e₁, inv_pow, Units.mul_inv_cancel_right]
    have hv0 := fun α => valueAtZero_linearCombination_integral_sections (hlin α) (fun i => a i α) (fun i => ha i α)
    have key := val_eq_of_approx y.hϖ y.hv c x₀ a
      (fun i e => ExpansionValueZero.value_sub_sum_mem y.P.U.toUnifPre e q (σ i) (fi i) (hE i e) (x₀ i) (hx₁ i)
        (a i) (ha i)) χ r r' hr ((congrArg y.v (valueAtZero_unique_of_stalk_reading hx (hv0 χ))).symm.trans hvx)
      (fun β hβ => GC.valuation_ge_at_zero y.hϖ y.hv (ho β hβ) (PhiValue.valueAtZero_of_sectionValue _ F q β _ _ (hv0 β)))
    have e : MvPowerSeries.constantCoeff f = (∑ i, c i * TWO.algVF (V := V) (F := F) (x₀ i)) *
        TWO.algVF (V := V) (F := F) ((u * w⁻¹) ^ q).val := by
      rw [hfe, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_map, hgi, map_mul, _root_.mul_assoc]
    rw [e, AddValuation.map_mul, key]
    exact (congrArg _ (GC.v_alg_unit y.hv _)).trans (add_zero _)
end GlobalTheory.GermValuation
