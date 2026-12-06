-- Prove2me | solution 2 for P2M_GlobalTheory_NL_SatPhiSpan_Qpow_mem__span_satM_8f8bbcc40559
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:42:31.004147+00:00
-- url     : https://prove2.me/submissions/43552cec-8b0f-4283-8c59-c289d87a9b1c

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan
import Theorems.hex_b7.hex_b9.Thm_GlobalTheory_NL_SatPhiSpan_basisDD_apply
import Theorems.hex_20.hex_ae.Thm_GlobalTheory_NL_SatPhiSpan_span_phi_eq_top
import Theorems.hex_23.hex_82.Thm_GlobalTheory_NL_SatPhiSpan_phi_injective
import Theorems.hex_17.hex_42.Thm_GlobalTheory_NL_SatPhiSpan_mem_span_of_smul_mem
import Theorems.hex_41.hex_26.Thm_P2M_GlobalTheory_NL_SatPhiSpan__D_smulA_538aa98fe2a8
import Theorems.hex_e1.hex_3c.Thm_GlobalTheory_NL_SatPhiSpan_Qpow_mem_of_mem_image
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_NL_Coker_le_satM
import Theorems.hex_0f.hex_80.Thm_GlobalTheory_NL_Coker_satM_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}
namespace GlobalTheory.NL.SatPhiSpan
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (l : ℕ) (hpl : PD.p = l)
    (htf : ∀ (k : ℕ) (a : LetA O n), ((PD.p : ℕ) : LetA O n) ^ k * a = 0 → a = 0)
    (π : LatHom T₁.L T₂.L) (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ)
    (hfree : FreeA W T₂ (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)))
    (hbc : IsBaseChange W.EE (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)).subtype) :
    ∀ y ∈ satM l ((W.N T₁).map (mapA W π)) (W.N T₂), ∃ k : ℕ,
      W.Q ^ k • y ∈ φspan W T₂ (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) := by
  subst hpl
  have hN2 : (W.N T₁).map (mapA W π) ≤ W.N T₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact W.map_N π hc₁ hc₂ x hx
  have hS : (W.N T₁).map (mapA W π) ≤ satM PD.p ((W.N T₁).map (mapA W π)) (W.N T₂) :=
    le_satM PD.p hN2
  obtain ⟨r, b, hbS, hu⟩ := hfree
  have hβb : ∀ j, basisDD hbS hu hbc j = b j := basisDD_apply hbS hu hbc
  have hβ : ∀ j, ∃ m : ℕ, W.Q ^ m • basisDD hbS hu hbc j ∈
      Submodule.span (LetA O n) (Set.range (W.φD T₂)) := by
    intro j
    obtain ⟨m, hm⟩ := W.N_φinv T₂ (basisDD hbS hu hbc j)
      (by rw [hβb]; exact satM_le _ _ _ (hbS j))
    exact ⟨m, Submodule.span_mono (Set.image_subset_range _ _) hm⟩
  have htop := span_phi_eq_top (basisDD hbS hu hbc) hβ
  have hinj := phi_injective (basisDD hbS hu hbc) htop
  set c : Fin r → W.DD T₂ := fun j => W.φD T₂ (basisDD hbS hu hbc j) with hc
  have hsurj : ∀ z : W.DD T₂, ∃ e : Fin r → W.EE, ∑ j, e j • c j = z := fun z =>
    (Submodule.mem_span_range_iff_exists_fun W.EE).1 (htop ▸ Submodule.mem_top)
  have hcb : ∀ j, c j = W.φD T₂ (b j) := fun j => by simp only [hc, hβb]
  have hRc : φspan W T₂ (satM PD.p ((W.N T₁).map (mapA W π)) (W.N T₂)) =
      Submodule.span (LetA O n) (Set.range c) := by
    apply le_antisymm
    · rw [φspan, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, -⟩ := hu x hx
      rw [ha, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [φD_smulA]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hcb j⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hcb]
      exact Submodule.subset_span ⟨b j, hbS j, rfl⟩
  intro y hy
  obtain ⟨-, k, hk1, hk2⟩ := hy
  obtain ⟨j₁, hj₁⟩ := Qpow_mem_of_mem_image π hS hk1
  obtain ⟨j₂, hj₂⟩ := Qpow_mem_of_mem_image π hS hk2
  refine ⟨j₁ + j₂, ?_⟩
  rw [hRc] at hj₁ hj₂ ⊢
  apply mem_span_of_smul_mem htf c hsurj hinj _ k
  · have e : ((PD.p : ℕ) : LetA O n) ^ k • W.Q ^ (j₁ + j₂) • y =
        W.Q ^ j₂ • W.Q ^ j₁ • ((PD.p : ℕ) : LetA O n) ^ k • y := by
      simp only [smul_smul]; congr 1; ring
    rw [e]
    exact Submodule.smul_mem _ _ hj₁
  · have e : (letπ : LetA O n) ^ k • W.Q ^ (j₁ + j₂) • y =
        W.Q ^ j₁ • W.Q ^ j₂ • (letπ : LetA O n) ^ k • y := by
      simp only [smul_smul]; congr 1; ring
    rw [e]
    exact Submodule.smul_mem _ _ hj₂
end GlobalTheory.NL.SatPhiSpan
