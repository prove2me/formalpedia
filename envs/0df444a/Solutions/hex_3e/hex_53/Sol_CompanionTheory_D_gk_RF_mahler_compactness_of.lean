-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.mahler_compactness_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:56.720859+00:00
-- url     : https://prove2.me/submissions/3bb42daa-eb44-44b6-846a-4a42b9d1b23a

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Theorems.hex_5d.hex_da.Thm_CompanionTheory_D_gk_RF_PE_finite_bdd
import Theorems.hex_27.hex_56.Thm_CompanionTheory_D_gk_RF_PE_exists_den
import Theorems.hex_08.hex_e6.Thm_CompanionTheory_D_gk_RF_PE_IntM_mul
import Theorems.hex_13.hex_5d.Thm_CompanionTheory_D_gk_RF_PE_IntM_conjT
import Theorems.hex_df.hex_11.Thm_CompanionTheory_D_gk_RF_PE_uMat_mul_inv
import Theorems.hex_38.hex_fe.Thm_CompanionTheory_D_gk_RF_PE_uMat_inv_mul
import Theorems.hex_42.hex_31.Thm_CompanionTheory_D_gk_RF_PE_hf_uMat
import Theorems.hex_38.hex_da.Thm_CompanionTheory_D_gk_RF_PE_norm_hf_le
import Theorems.hex_1f.hex_bc.Thm_CompanionTheory_D_gk_RF_PE_isCompact_inv_bdd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S PE
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : Transp → GamSub → Mahler := by
  classical
  intro hT _ I M hM R
  obtain ⟨hJ, hs, hh, -, -, -, -, hG⟩ := hT I
  obtain ⟨c, hc, hcJ⟩ := exists_den fun p : Fin I.n × Fin I.n => I.J p.1 p.2
  have hcJ' : IntM ((c : I.E) • I.J) := fun i j => hcJ (i, j)
  have hc0 : (c : I.E) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  set T : ℝ := I.n * |R| + |R| + 1 with hTd
  have hT0 : 0 ≤ T := by positivity
  set s : ℝ := T + |R|

  have hfin : {G : Matrix (Fin I.n) (Fin I.n) I.E | ∀ i j, IsIntegral ℤ ((c : I.E) * G i j) ∧
      ∀ v, ‖I.φ v ((c : I.E) * G i j)‖ ≤ c * (I.n * (s * s))}.Finite := by
    have h1 := Set.Finite.pi' fun _ : Fin I.n => Set.Finite.pi' fun _ : Fin I.n =>
      (finite_bdd I hs (c * (I.n * (s * s)))).preimage (f := fun x : I.E => (c : I.E) * x)
        (mul_right_injective₀ hc0).injOn
    exact h1.subset fun G hG' i j => hG' i j
  have := hfin.to_subtype
  obtain ⟨D, hD, hDG⟩ := exists_den fun p : {G // G ∈ _} × Fin I.n × Fin I.n =>
    ((p.1 : {G // G ∈ {G : Matrix (Fin I.n) (Fin I.n) I.E | ∀ i j, IsIntegral ℤ ((c : I.E) * G i j) ∧
      ∀ v, ‖I.φ v ((c : I.E) * G i j)‖ ≤ c * (I.n * (s * s))}}) : Matrix (Fin I.n) (Fin I.n) I.E)⁻¹ p.2.1 p.2.2
  set k : ℕ := M * D * c with hk
  have hk0 : (k : 𝓞 I.E) ≠ 0 := by
    have : k ≠ 0 := by positivity
    exact_mod_cast this
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(k : 𝓞 I.E)}) (by simpa using hk0)
  let 𝔅 : Set (Matrix (Fin I.n) (Fin I.n) (𝓞 I.E)) := {B | IsUnit (B.map (algebraMap (𝓞 I.E) I.E)).det ∧
    ∀ i j, IsIntegral ℤ ((c : I.E) * ((B.map (algebraMap (𝓞 I.E) I.E))ᴴ * I.J * B.map (algebraMap (𝓞 I.E) I.E)) i j) ∧
      ∀ v, ‖I.φ v ((c : I.E) * ((B.map (algebraMap (𝓞 I.E) I.E))ᴴ * I.J * B.map (algebraMap (𝓞 I.E) I.E)) i j)‖ ≤
        c * (I.n * (s * s))}
  let κ : Matrix (Fin I.n) (Fin I.n) (𝓞 I.E) → Matrix (Fin I.n) (Fin I.n) I.E ×
      (Fin I.n → Fin I.n → 𝓞 I.E ⧸ Ideal.span {(k : 𝓞 I.E)}) := fun B =>
    ((B.map (algebraMap (𝓞 I.E) I.E))ᴴ * I.J * B.map (algebraMap (𝓞 I.E) I.E), fun i j => Ideal.Quotient.mk _ (B i j))
  have hκ : (κ '' 𝔅).Finite := (hfin.prod Set.finite_univ).subset (by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨hB.2, trivial⟩)
  have := hκ.to_subtype
  choose rp hrp hrpκ using fun z : κ '' 𝔅 => z.2
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : (κ '' 𝔅) × InfinitePlace I.F × Fin I.n × Fin I.n =>
    ‖((((rp p.1).map (algebraMap (𝓞 I.E) I.E))⁻¹).map (I.φ p.2.1) * I.P p.2.1) p.2.2.1 p.2.2.2‖).bddAbove
  refine ⟨_, isCompact_inv_bdd I (I.n * (s * K)), fun y hy => ?_⟩
  have hW : ∀ v, Wv I ⊤ v = ⊤ := fun v => by
    have h1 := (hT I).2.2.2.1 v ⊥
    have e1 : perp I.J ⊥ = ⊤ := eq_top_iff.2 fun z _ w hw => by rw [(Submodule.mem_bot _).1 hw]; simp [hf]
    have e2 : Wv I ⊥ v = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [(Submodule.mem_bot _).1 hu]
      funext i; simp [atV, mulVec, dotProduct]
    rw [e1, e2] at h1
    rw [h1]
    exact eq_top_iff.2 fun z _ w hw => by rw [(Submodule.mem_bot _).1 hw]; simp [hf]
  choose b hbI _ hbR using fun i : Fin I.n =>
    hy (fun v => uMat (y v) *ᵥ Pi.single i (T : ℂ)) fun v => by rw [hW]; trivial
  let B : Matrix (Fin I.n) (Fin I.n) (𝓞 I.E) := fun j i => ⟨b i j, hbI i j⟩
  set B' : Matrix (Fin I.n) (Fin I.n) I.E := B.map (algebraMap (𝓞 I.E) I.E) with hB'
  let Q : InfinitePlace I.F → Matrix (Fin I.n) (Fin I.n) ℂ := fun v => uMat (y v)⁻¹ * (I.P v)⁻¹ * B'.map (I.φ v)
  have hQ : ∀ v j i, Q v j i = vecAt I y (b i) v j := fun v j i => by
    simp only [Q, vecAt, atV, mulVec_mulVec]
    rfl
  have hQR : ∀ v j i, ‖(Pi.single i (T : ℂ) : Fin I.n → ℂ) j - Q v j i‖ ≤ |R| := fun v j i => by
    have h1 := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ v).trans ((hbR i).trans (le_abs_self R)))
    rw [hQ]
    simpa only [Pi.sub_apply, mulVec_mulVec, uMat_inv_mul, one_mulVec] using h1
  have hQs : ∀ v j i, ‖Q v j i‖ ≤ s := fun v j i => by
    have h1 := hQR v j i
    have h2 : ‖(Pi.single i (T : ℂ) : Fin I.n → ℂ) j‖ ≤ T := by
      by_cases h : j = i
      · subst h; simp [abs_of_nonneg hT0]
      · simp [Pi.single_eq_of_ne h, hT0]
    have := norm_sub_norm_le (Q v j i) ((Pi.single i (T : ℂ) : Fin I.n → ℂ) j)
    rw [norm_sub_rev] at this
    linarith
  have hBu : IsUnit B'.det := by
    obtain ⟨v⟩ : Nonempty (InfinitePlace I.F) := inferInstance
    have h1 : (Q v).det ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun j => by
      have h2 := hQR v j j
      rw [Pi.single_eq_same] at h2
      have h3 := norm_sub_norm_le (T : ℂ) (Q v j j)
      rw [Complex.norm_real, Real.norm_of_nonneg hT0] at h3
      have h4 : ∑ i ∈ Finset.univ.erase j, ‖Q v j i‖ ≤ I.n * |R| := by
        refine (Finset.sum_le_card_nsmul _ _ |R| fun i hi => ?_).trans ?_
        · have := hQR v j i
          rwa [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi).symm, zero_sub, norm_neg] at this
        · rw [nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      linarith
    refine (Ne.isUnit fun h0 => h1 ?_)
    simp only [Q, det_mul]
    rw [show (B'.map (I.φ v)).det = I.φ v B'.det from ((I.φ v).map_det B').symm, h0, map_zero, mul_zero]
  have hBint : ∀ A : Matrix (Fin I.n) (Fin I.n) (𝓞 I.E), IntM (A.map (algebraMap (𝓞 I.E) I.E)) :=
    fun A i j => (A i j).2
  have hB𝔅 : B ∈ 𝔅 := ⟨hBu, fun i j => ⟨by
      have := ((hBint B).conjT.mul hcJ').mul (hBint B) i j
      rwa [Matrix.mul_smul, Matrix.smul_mul] at this, fun v => by
      have e : (B'ᴴ * I.J * B') i j = hf I.J (b i) (b j) := by
        rw [Matrix.mul_assoc]; rfl
      rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, e, ← hh, ← hf_uMat (y v)⁻¹]
      exact mul_le_mul_of_nonneg_left (norm_hf_le _ (fun l => (congrArg norm (hQ v l i)).ge.trans (hQs v l i))
        fun l => (congrArg norm (hQ v l j)).ge.trans (hQs v l j))
        (Nat.cast_nonneg c)⟩⟩
  let z : κ '' 𝔅 := ⟨κ B, B, hB𝔅, rfl⟩
  set B₀ : Matrix (Fin I.n) (Fin I.n) I.E := (rp z).map (algebraMap (𝓞 I.E) I.E) with hB₀
  have hB₀u : IsUnit B₀.det := (hrp z).1
  have hGr : B₀ᴴ * I.J * B₀ = B'ᴴ * I.J * B' := congrArg Prod.fst (hrpκ z)
  have hJu : IsUnit I.J.det := I.J_det.isUnit
  have hcong : ∃ A : Matrix (Fin I.n) (Fin I.n) I.E, IntM A ∧ B₀ - B' = (k : I.E) • A := by
    have : ∀ i j, ∃ a : 𝓞 I.E, a * k = rp z i j - B i j := fun i j =>
      Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun (congrFun (congrArg Prod.snd (hrpκ z)) i) j))
    choose a ha using this
    refine ⟨fun i j => a i j, fun i j => (a i j).2, Matrix.ext fun i j => ?_⟩
    have := congrArg (algebraMap (𝓞 I.E) I.E) (ha i j)
    rw [map_mul, map_natCast, map_sub] at this
    exact this.symm.trans (mul_comm _ _)
  obtain ⟨A, hA, hAe⟩ := hcong
  have hDi : IntM ((D : I.E) • (B'ᴴ * I.J * B')⁻¹) := fun i j => hDG (⟨_, hB𝔅.2⟩, i, j)
  have key : ∀ C : Matrix (Fin I.n) (Fin I.n) I.E, IntM C → IsUnit C.det → Cᴴ * I.J * C = B'ᴴ * I.J * B' →
      IntM (((D * c : ℕ) : I.E) • C⁻¹) := fun C hC hCu e => by
    have hCh : IsUnit Cᴴ.det := by rw [det_conjTranspose]; exact hCu.star
    have e2 : (B'ᴴ * I.J * B')⁻¹ * Cᴴ * I.J = C⁻¹ := by
      rw [← e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hCh, Matrix.nonsing_inv_mul _ hJu, Matrix.mul_one]
    have := (hDi.mul hC.conjT).mul hcJ'
    rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, e2, smul_smul, mul_comm, ← Nat.cast_mul] at this
  have cong : ∀ C C' A' : Matrix (Fin I.n) (Fin I.n) I.E, IntM A' → C' - C = (k : I.E) • A' → IsUnit C.det →
      IntM (((D * c : ℕ) : I.E) • C⁻¹) → Cong I M (C' * C⁻¹) := fun C C' A' hA' e hu hi i j => by
    refine ⟨_, hA'.mul hi i j, ?_⟩
    have : C' * C⁻¹ - 1 = (M : I.E) • (A' * (((D * c : ℕ) : I.E) • C⁻¹)) := by
      rw [← Matrix.mul_nonsing_inv _ hu, ← Matrix.sub_mul, e, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hk]
      push_cast
      rw [mul_assoc]
    rw [this]; rfl
  let γ : GL (Fin I.n) I.E := ⟨B₀ * B'⁻¹, B' * B₀⁻¹,
    by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hBu, Matrix.mul_nonsing_inv _ hB₀u],
    by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hB₀u, Matrix.mul_nonsing_inv _ hBu]⟩
  have hγU : γ ∈ Formalism.UG.UJ (starRingEnd I.E) I.J := by
    show (B₀ * B'⁻¹)ᴴ * I.J * (B₀ * B'⁻¹) = I.J
    have hBh : IsUnit B'ᴴ.det := by rw [det_conjTranspose]; exact hBu.star
    calc (B₀ * B'⁻¹)ᴴ * I.J * (B₀ * B'⁻¹) = B'ᴴ⁻¹ * (B₀ᴴ * I.J * B₀) * B'⁻¹ := by
          rw [conjTranspose_mul, conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = I.J := by
          rw [hGr, Matrix.mul_assoc B'ᴴ, Matrix.nonsing_inv_mul_cancel_left _ _ hBh,
            Matrix.mul_nonsing_inv_cancel_right _ _ hBu]
  obtain ⟨g, hg⟩ := hG γ hγU
  refine ⟨g, ⟨γ, ⟨hγU, cong B' B₀ A hA hAe hBu (key B' (hBint B) hBu rfl),
    cong B₀ B' (-A) (fun i j => (hA i j).neg) (by rw [smul_neg, ← hAe, neg_sub]) hB₀u
      (key B₀ (hBint _) hB₀u hGr)⟩, hg⟩, fun v i j => ?_⟩
  have hP : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
  have e : uMat ((g * y) v)⁻¹ = Q v * (B₀⁻¹.map (I.φ v) * I.P v) := by
    have e1 : uMat ((g * y) v) = atM I v (B₀ * B'⁻¹) * uMat (y v) := by
      rw [← show uMat (g v) = _ from hg v]; rfl
    have e2 : Q v * (B₀⁻¹.map (I.φ v) * I.P v) * uMat ((g * y) v) = 1 := by
      have e3 : B'.map (I.φ v) * B₀⁻¹.map (I.φ v) * (B₀ * B'⁻¹).map (I.φ v) = 1 := by
        rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hB₀u,
          Matrix.mul_nonsing_inv _ hBu, Matrix.map_one _ (map_zero _) (map_one _)]
      calc _ = uMat (y v)⁻¹ * ((I.P v)⁻¹ * ((B'.map (I.φ v) * B₀⁻¹.map (I.φ v) * (I.P v * (I.P v)⁻¹) *
            (B₀ * B'⁻¹).map (I.φ v)) * I.P v)) * uMat (y v) := by
            rw [e1]; simp only [Q, atM, Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hP, Matrix.mul_one, e3, Matrix.one_mul, Matrix.nonsing_inv_mul _ hP,
              Matrix.mul_one, uMat_inv_mul]
    rw [← Matrix.one_mul (uMat ((g * y) v)⁻¹), ← e2, Matrix.mul_assoc, uMat_mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (s * K) fun l _ => ?_).trans (by simp))
  rw [norm_mul]
  exact mul_le_mul (hQs v i l) (hK ⟨(z, v, l, j), rfl⟩) (norm_nonneg _) ((norm_nonneg _).trans (hQs v i l))
end CompanionTheory.D.gk.RF
