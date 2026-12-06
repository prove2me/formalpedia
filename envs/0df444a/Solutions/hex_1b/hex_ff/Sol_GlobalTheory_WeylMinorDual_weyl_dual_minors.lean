-- Prove2me | solution 1 for GlobalTheory.WeylMinorDual.weyl_dual_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:54:45.476159+00:00
-- url     : https://prove2.me/submissions/f0901726-a9b7-4544-b1db-707618027a4e

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Theorems.hex_c0.hex_d7.Thm_GlobalTheory_WeylMinorDual_weyl_add
import Theorems.hex_3b.hex_b4.Thm_GlobalTheory_WeylMinorDual_bidet_lead
import Theorems.hex_69.hex_00.Thm_GlobalTheory_WeylMinorDual_shapeDeg_colLen
import Theorems.hex_98.hex_32.Thm_GlobalTheory_WeylMinorDual_dualWeyl_eq_span_colProd
import Theorems.hex_cd.hex_c7.Thm_GlobalTheory_WeylMinorDual_tensorLat_span
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_WeylMinorDual_tensorLat_map_mul
import Theorems.hex_2c.hex_df.Thm_GlobalTheory_WeylMinorDual_mem_localization_span_iff
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_WeylMinorDual_natW_cast
import Theorems.hex_9d.hex_99.Thm_GlobalTheory_WeylMinorDual_map_gdet
import Theorems.hex_86.hex_35.Thm_GlobalTheory_WeylMinorDual_ten_gdet
import Theorems.hex_19.hex_1f.Thm_GlobalTheory_WeylMinorDual_gdet_ne_zero
import Theorems.hex_0a.hex_c9.Thm_GlobalTheory_WeylMinorDual_aeval_nablaX
import Theorems.hex_23.hex_39.Thm_GlobalTheory_WeylMinorDual_fockB_ten
import Theorems.hex_64.hex_3e.Thm_GlobalTheory_WeylMinorDual_fockB_map
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fe.hex_68.Thm_Formalism_L2_DIV_fk_map_bidet
import Theorems.hex_c4.hex_b3.Thm_Formalism_L2_DIV_fockBL_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_8d.Thm_GlobalTheory_StdDual_dualWeyl_toK
import Theorems.hex_fb.hex_77.Thm_GlobalTheory_StdDual_exists_dual_bases
import Theorems.hex_23.hex_55.Thm_GlobalTheory_StdDual_span_image_eq
import Theorems.hex_29.hex_c6.Thm_GlobalTheory_StdDual_weyl_toK
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_StdLatSpan_std_fg_span
import Theorems.hex_18.hex_00.Thm_GlobalTheory_StdLatSpan_toK_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility
namespace GlobalTheory.WeylMinorDual
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (ν : ι → YoungDiagram) (lam : ι → DomWeight n) (e : ι → ℕ), (∀ s (r : Fin n), ((ν s).rowLen r : ℤ) = (lam s).w r - (lam s).detShift + e s) → (∀ s, (ν s).colLen 0 ≤ n) → ∃ c : ℚ, 0 < c ∧ (∀ w : HeightOneSpectrum (𝓞 K), ∀ P ∈ Formalism.L2.DIV.VV K lam, P ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (delStd K lam) ↔ ∀ J : KM.ColChoice n ν, ((c : K)⁻¹ * fockB (P * ∏ τ, frDet K n τ ^ e τ) (MvPolynomial.aeval (R := ℤ) (fun v : ι × ℕ × Fin n => if h : v.2.1 < n then (X (v.1, v.2.2, (⟨v.2.1, h⟩ : Fin n)) : Pol K ι n) else 0) (KM.nablaX n ν J))) ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ∧ ∀ J : KM.ColChoice n ν, (∀ s (k : Fin ((ν s).rowLen 0)) (i : Fin ((ν s).colLen k)), (J s k i : ℕ) = i) → (c : K) = fockB (MvPolynomial.aeval (R := ℤ) (fun v : ι × ℕ × Fin n => if h : v.2.1 < n then (X (v.1, v.2.2, (⟨v.2.1, h⟩ : Fin n)) : Pol K ι n) else 0) (KM.nablaX n ν J)) (MvPolynomial.aeval (R := ℤ) (fun v : ι × ℕ × Fin n => if h : v.2.1 < n then (X (v.1, v.2.2, (⟨v.2.1, h⟩ : Fin n)) : Pol K ι n) else 0) (KM.nablaX n ν J)) := by
  classical
  intro K _ _ ι _ _ n ν lam e hrow hν
  set μ : ι → Fin n → ℕ := fun s r => (ν s).rowLen r with hμ
  have hμe : ∀ s, μ s = fun r => (lam s).natW r + e s := by
    intro s
    funext r
    have h1 := hrow s r
    have h2 := natW_cast (lam s) r
    simp only [hμ]
    omega
  have hanti : ∀ s, Antitone (μ s) := fun s a b hab => (ν s).rowLen_anti _ _ hab
  haveI : ∀ τ, Fintype (ssIdx n n (μ τ)) := fun τ => (sSIdxFinite n n _).fintype
  choose b d hb hd hbd using fun τ => GlobalTheory.StdDual.exists_dual_bases n (μ τ) (hanti τ)
  set N : ι → ℚ := fun s => fockQ (hw ℚ (le_refl n) (μ s)) (hw ℚ (le_refl n) (μ s)) with hN
  have hNpos : ∀ s, 0 < N s := fun s => (fockQPos _ _ (hw ℚ (le_refl n) (μ s))).2 (hwNe ℚ n n le_rfl _)
  have hc : 0 < ∏ s, N s := Finset.prod_pos fun s _ => hNpos s
  have hcK : ((∏ s, N s : ℚ) : K) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨∏ s, N s, hc, ?_, ?_⟩
  · intro w P hP
    set φ := algebraMap ℚ K with hφ
    set E : Pol K ι n := ∏ τ, frDet K n τ ^ e τ with hE
    have hEt : (ten fun τ => gdet K n ^ e τ) = E := ten_gdet n e
    have hE0 : E ≠ 0 := by
      rw [← hEt]
      refine Finset.prod_ne_zero_iff.mpr fun τ _ => ?_
      exact (map_ne_zero_iff _ (rename_injective _ (Prod.mk_right_injective τ))).mpr
        (pow_ne_zero _ (gdet_ne_zero K n))
    have hB : Submodule.span (𝓞 K) (Set.range fun J : KM.ColChoice n ν =>
          ten fun s => colProd K n (ν s) (hν s) (J s)) =
        Submodule.span (𝓞 K) (Set.range fun i : (∀ τ, ssIdx n n (μ τ)) => ten fun τ => map φ (b τ (i τ))) := by
      refine (tensorLat_span (fun s => colProd K n (ν s) (hν s))).symm.trans
        (Eq.trans ?_ (tensorLat_span (fun τ i => map φ (b τ i))))
      congr 1
      funext τ
      have h1 := GlobalTheory.StdDual.dualWeyl_toK K n (μ τ)
      rw [← GlobalTheory.StdDual.span_image_eq _ _ (hb τ), ← Set.range_comp, dualWeyl_eq_span_colProd _ _ _ (hν τ),
        Submodule.map_span, ← Set.range_comp] at h1
      refine Eq.trans ?_ h1
      congr 2
      funext J
      exact (fk_map_bidet (algebraMap (𝓞 K) K) _ _ _).symm
    have hD : Submodule.span (𝓞 K) (Set.range fun i : (∀ τ, ssIdx n n (μ τ)) => ten fun τ => map φ (d τ (i τ))) =
        (delStd K lam).map (LinearMap.mulRight (𝓞 K) E) := by
      rw [← tensorLat_span (fun τ i => map φ (d τ i)), ← hEt, delStd, ← tensorLat_map_mul]
      congr 1
      funext τ
      have h1 := GlobalTheory.StdDual.weyl_toK K n (μ τ)
      rw [← GlobalTheory.StdDual.span_image_eq _ _ (hd τ), ← Set.range_comp] at h1
      refine Eq.trans h1.symm ?_
      rw [hμe, weyl_add, delSq, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, GlobalTheory.StdLatSpan.toK_apply, map_mul, map_pow,
        map_gdet]
    have hx : P * E ∈ Submodule.span K
        (Set.range fun i : (∀ τ, ssIdx n n (μ τ)) => ten fun τ => map φ (d τ (i τ))) := by
      rw [← Submodule.span_span_of_tower (𝓞 K), hD]
      rw [← (GlobalTheory.StdLatSpan.std_fg_span K ι n lam).2.2.2] at hP
      have h1 := Submodule.mem_map_of_mem (f := LinearMap.mulRight K E) hP
      rw [Submodule.map_span] at h1
      exact h1
    have key := mem_localization_span_iff w.asIdeal ((((∏ s, N s : ℚ) : K))⁻¹ • fockBL) _ _ (by
      intro i j
      rw [LinearMap.smul_apply, LinearMap.smul_apply, fockBL_apply, fockB_ten, smul_eq_mul]
      simp only [hφ, fockB_map]
      have hs : ∀ τ, fockQ (d τ (i τ)) (b τ (j τ)) = if j τ = i τ then N τ else 0 := fun τ =>
        (fockQPos _ _ _).1.trans (hbd τ _ _)
      simp only [hs]
      split_ifs with hij
      · subst hij
        simp only [if_true]
        rw [← Rat.cast_prod]
        exact inv_mul_cancel₀ hcK
      · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hij
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ τ)
          (by rw [if_neg (Ne.symm hτ), Rat.cast_zero])))
      _ hB _ hx
    simp only [aeval_nablaX n ν hν]
    refine Iff.trans ?_ key
    rw [hD]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [← smul_mul_assoc]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨y, hy, hye⟩
      rwa [← mul_right_cancel₀ hE0 hye]
  · intro J hJ
    rw [aeval_nablaX n ν hν, fockB_ten, Rat.cast_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    have : colProd K n (ν s) (hν s) (J s) = map (algebraMap ℚ K) (hw ℚ (le_refl n) (μ s)) := by
      rw [lclosedeq_hw_map, colProd, bidet_lead K n _ _ _ (hJ s), shapeDeg_colLen]
    rw [this, fockB_map]
end GlobalTheory.WeylMinorDual
