-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isWeilMeasure_weilMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:06:49.948518+00:00
-- url     : https://prove2.me/submissions/85680fef-9719-48ab-90d7-60ee3096d6d2

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Theorems.hex_aa.hex_ae.Thm_GroundTheory_Automorphic_RightCosetSpace_inv_eq_self_of_isMulRightInvariant
import Theorems.hex_a0.hex_5d.Thm_GroundTheory_Automorphic_RightCosetSpace_isMulRightInvariant_centralizer
import Theorems.hex_8a.hex_fa.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_centralizerLattice_univ_ne_zero_ne_top
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_83.hex_d1.Thm_GroundTheory_Automorphic_RightCosetSpace_isFundamentalDomain_centralizerLattice
import Theorems.hex_c7.hex_76.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_quotientMeasure
import Theorems.hex_3b.hex_15.Thm_GroundTheory_Automorphic_RightCosetSpace_measurable_mapOfLe
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_90.hex_4d.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_univ
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply



set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure] (γ : Γ)
    (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure] :
    IsWeilMeasure (Subgroup.centralizer {(γ : G)}) μ ν (weilMeasure Γ μ γ ν) := by
  intro φ F hφ hF
  have := isMulRightInvariant_centralizer Γ γ ν
  have hinv := inv_eq_self_of_isMulRightInvariant ν
  obtain ⟨hv0, hvtop⟩ := quotientMeasure_centralizerLattice_univ_ne_zero_ne_top Γ γ ν
  set vol := quotientMeasure (centralizerLattice Γ (γ : G)) ν univ with hvol
  set E := fundamentalDomain (centralizerIn Γ (γ : G)) with hE
  have hEm : MeasurableSet E := measurableSet_fundamentalDomain _
  have hm2 : Measurable fun p : G × Subgroup.centralizer {(γ : G)} => φ ((p.2 : G) * p.1) :=
    hφ.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst).measurable
  have hFm : Measurable F := by
    refine measurable_from_quotient.2 ?_
    have : F ∘ Quotient.mk'' = fun x => ∫⁻ h, φ ((h : G) * x) ∂ν := funext hF
    rw [this]
    exact hm2.lintegral_prod_right'

  have hS : ∀ y : G, ν {h : Subgroup.centralizer {(γ : G)} | (h : G)⁻¹ * y ∈ E} = vol := by
    intro y
    have h1 : {h : Subgroup.centralizer {(γ : G)} | (h : G)⁻¹ * y ∈ E} =
        {k : Subgroup.centralizer {(γ : G)} | (k : G) * y ∈ E}⁻¹ := by
      ext h
      simp
    rw [h1, ← Measure.inv_apply, hinv]
    exact (quotientMeasure_univ ν (isFundamentalDomain_centralizerLattice Γ (γ : G) ν y)).symm
  rw [weilMeasure, lintegral_smul_measure, lintegral_map hFm (measurable_mapOfLe _),
    lintegral_quotientMeasure]
  simp only [mapOfLe_mk, hF]
  rw [← hvol, ← hE]
  rw [smul_eq_mul, lintegral_lintegral_swap
    (f := fun (g : G) (h : Subgroup.centralizer {(γ : G)}) => φ ((h : G) * g)) hm2.aemeasurable]
  have key : ∀ h : Subgroup.centralizer {(γ : G)},
      ∫⁻ x in E, φ ((h : G) * x) ∂μ = ∫⁻ y, E.indicator 1 ((h : G)⁻¹ * y) * φ y ∂μ := by
    intro h
    rw [← lintegral_indicator hEm,
      ← lintegral_mul_left_eq_self (fun y => E.indicator 1 ((h : G)⁻¹ * y) * φ y) (h : G)]
    refine lintegral_congr fun x => ?_
    show E.indicator (fun x => φ ((h : G) * x)) x =
      E.indicator 1 ((h : G)⁻¹ * ((h : G) * x)) * φ ((h : G) * x)
    rw [inv_mul_cancel_left]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  simp_rw [key]
  have hm3 : Measurable fun p : Subgroup.centralizer {(γ : G)} × G =>
      E.indicator 1 ((p.1 : G)⁻¹ * p.2) * φ p.2 :=
    ((measurable_one.indicator hEm).comp
      (((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd).measurable)).mul
      (hφ.comp measurable_snd)
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  have inner : ∀ y : G, ∫⁻ h : Subgroup.centralizer {(γ : G)},
      E.indicator 1 ((h : G)⁻¹ * y) * φ y ∂ν = vol * φ y := by
    intro y
    have hmy : Measurable fun h : Subgroup.centralizer {(γ : G)} =>
        E.indicator (1 : G → ℝ≥0∞) ((h : G)⁻¹ * y) :=
      (measurable_one.indicator hEm).comp
        ((continuous_subtype_val.inv.mul continuous_const).measurable)
    rw [lintegral_mul_const _ hmy]
    congr 1
    have : (fun h : Subgroup.centralizer {(γ : G)} => E.indicator (1 : G → ℝ≥0∞) ((h : G)⁻¹ * y)) =
        {h : Subgroup.centralizer {(γ : G)} | (h : G)⁻¹ * y ∈ E}.indicator 1 := by
      funext h
      by_cases hh : (h : G)⁻¹ * y ∈ E
      · simp [hh]
      · simp [hh]
    have hSm : MeasurableSet {h : Subgroup.centralizer {(γ : G)} | (h : G)⁻¹ * y ∈ E} :=
      hEm.preimage (continuous_subtype_val.inv.mul continuous_const).measurable
    rw [this, lintegral_indicator_one hSm, hS y]
  simp_rw [inner]
  rw [lintegral_const_mul _ hφ, ← mul_assoc, ENNReal.inv_mul_cancel hv0 hvtop, one_mul]
end GroundTheory.Automorphic.RightCosetSpace
