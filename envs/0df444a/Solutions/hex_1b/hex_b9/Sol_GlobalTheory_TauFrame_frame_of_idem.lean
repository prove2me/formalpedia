-- Prove2me | solution 1 for GlobalTheory.TauFrame.frame_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:26.345083+00:00
-- url     : https://prove2.me/submissions/302930a5-ba85-44b8-a3da-adacb1cfca85

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis
import Theorems.hex_f3.hex_01.Thm_GlobalTheory_TauFrame_exists_sub_basis
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_TauFrame_norm_mul_le
import Theorems.hex_a8.hex_f9.Thm_GlobalTheory_TauFrame_norm_mulVec_le
import Theorems.hex_f1.hex_58.Thm_GlobalTheory_TauFrame_exists_bound_lt
import Theorems.hex_ce.hex_05.Thm_GlobalTheory_TauFrame_mem_mul
import Theorems.hex_0d.hex_c7.Thm_GlobalTheory_TauFrame_mem_subC
import Theorems.hex_01.hex_49.Thm_GlobalTheory_TauFrame_act_fix
import Theorems.hex_a9.hex_4b.Thm_P2M_GlobalTheory_TauFrame_map_mul__44ba703f95c9
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.TauFrame
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TauFrame
theorem _root_.solution (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ)
    (ha : IsActC act) (K : FinExt l) (m d r : ℕ)
    (M U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l))
    (Dm E : Matrix (Fin d) (Fin d) (PadicComplex l)) (g : GQ l) (hD : IsDec act χ K m M Dm U g)
    (hEM : ∀ σ ∈ Gj K m, E * M σ = M σ * E) (hEσ : ∀ σ ∈ Gj K m, E.map (act σ) = E)
    (hEF : ∀ i j, (Dm⁻¹ * E * Dm) i j ∈ subC (Ks K m))
    (R : Matrix (Fin r) (Fin d) (PadicComplex l)) (S : Matrix (Fin d) (Fin r) (PadicComplex l))
    (hR : ∀ i j, R i j ∈ subC (Ks K m) ∧ ‖R i j‖ ≤ 1)
    (hS : ∀ i j, S i j ∈ subC (Ks K m) ∧ ‖S i j‖ ≤ 1)
    (hRS : R * S = 1) (hRe : R * (Dm⁻¹ * E * Dm) = R) (heSR : (Dm⁻¹ * E * Dm) * S * R = Dm⁻¹ * E * Dm)
    (e : Fin d → Fin d → PadicComplex l) (u : Fin d → ℤ) (hli : LinearIndependent (PadicComplex l) e)
    (hfix : ∀ σ ∈ Gj K m, ∀ k, twAct act χ (u k) M σ (e k) = e k) (J : Set ℤ)
    (hJ : ∀ k, E.mulVec (e k) ≠ 0 → u k ∈ J) :
    Frame χ K m (fun σ => R * U σ * S) g ∧ HTBasis act χ (Gj K m) (fun σ => R * U σ * S) J ∧
    (∀ σ ∈ Gj K m, (R * Dm⁻¹) * M σ = (R * U σ * S) * (R * Dm⁻¹).map (act σ)) ∧
    ball l r ⊆ (R * Dm⁻¹).mulVec '' ball l d ∧
    (∀ x ∈ ball l d, (l : PadicComplex l) • (R * Dm⁻¹).mulVec x ∈ ball l r) ∧
    ∃ Q : Matrix (Fin d) (Fin r) (PadicComplex l), Q * (R * Dm⁻¹) = E := by
  obtain ⟨hdet, hDi, hDl, ⟨hgen, hcont, hint, hmul, hH, hg⟩, hrel⟩ := hD
  set e' := Dm⁻¹ * E * Dm with he'
  have h1 : Dm * Dm⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : Dm⁻¹ * Dm = 1 := Matrix.nonsing_inv_mul _ hdet
  have hDe : Dm * e' = E * Dm := by
    rw [he', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hfixm : ∀ σ ∈ Gj K m, ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) (PadicComplex l)),
      (∀ i j, X i j ∈ subC (Ks K m)) → X.map (act σ) = X := by
    intro σ hσ a b X hX
    ext i j
    exact act_fix ha hσ (hX i j)
  have hcomm : ∀ σ ∈ Gj K m, e' * U σ = U σ * e' := by
    intro σ hσ
    have : Dm * (e' * U σ) = Dm * (U σ * e') := by
      rw [← Matrix.mul_assoc, hDe, Matrix.mul_assoc, hrel σ hσ, ← Matrix.mul_assoc, hEM σ hσ,
        Matrix.mul_assoc, ← Matrix.mul_assoc Dm, hrel σ hσ, Matrix.mul_assoc]
      congr 1
      conv_lhs => rw [← hEσ σ hσ]
      conv_rhs => rw [← hfixm σ hσ e' hEF]
      rw [← map_mul', ← map_mul', hDe]
    have h3 := congrArg (fun X => Dm⁻¹ * X) this
    simpa only [← Matrix.mul_assoc, h2, Matrix.one_mul] using h3
  have hkey : ∀ σ ∈ Gj K m, R * U σ * S * R = R * U σ := by
    intro σ hσ
    have h3 : R * U σ = R * U σ * e' := by
      rw [Matrix.mul_assoc, ← hcomm σ hσ, ← Matrix.mul_assoc, hRe]
    calc R * U σ * S * R = R * U σ * (e' * S * R) := by
          conv_lhs => rw [h3]
          simp only [Matrix.mul_assoc]
      _ = R * U σ := by rw [heSR, ← h3]
  have heq : ∀ σ ∈ Gj K m, (R * Dm⁻¹) * M σ = (R * U σ * S) * (R * Dm⁻¹).map (act σ) := by
    intro σ hσ
    have h3 : Dm.map (act σ) * Dm⁻¹.map (act σ) = 1 := by
      rw [← map_mul', h1]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have h4 : Dm⁻¹ * M σ = U σ * Dm⁻¹.map (act σ) := by
      calc Dm⁻¹ * M σ = Dm⁻¹ * (M σ * Dm.map (act σ)) * Dm⁻¹.map (act σ) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, h3, Matrix.mul_one]
        _ = _ := by rw [← hrel σ hσ, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [map_mul', hfixm σ hσ R (fun i j => (hR i j).1), ← Matrix.mul_assoc, hkey σ hσ,
      Matrix.mul_assoc, h4, Matrix.mul_assoc]
  have hsec : R * Dm⁻¹ * (Dm * S) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dm⁻¹, h2, Matrix.one_mul, hRS]
  refine ⟨⟨hgen, ?_, ?_, ?_, ?_, ?_⟩, ?_, heq, ?_, ?_, ?_⟩
  · intro a b
    simp only [Matrix.mul_apply]
    refine continuousOn_finset_sum _ fun k _ => ContinuousOn.mul ?_ continuousOn_const
    exact continuousOn_finset_sum _ fun j _ => ContinuousOn.mul continuousOn_const (hcont _ _)
  · intro σ hσ a b
    refine ⟨mem_subC.1 (mem_mul _ _ _ (mem_mul _ _ _ (fun i j => (hR i j).1)
      (fun i j => mem_subC.2 (hint σ hσ i j).1)) (fun i j => (hS i j).1) a b), ?_⟩
    have := norm_mul_le (R * U σ) S (mul_nonneg zero_le_one zero_le_one) zero_le_one
      (norm_mul_le R (U σ) zero_le_one zero_le_one (fun i j => (hR i j).2)
        (fun i j => (hint σ hσ i j).2)) (fun i j => (hS i j).2) a b
    simpa using this
  · intro σ hσ τ hτ
    simp only
    rw [hmul σ hσ τ hτ, ← Matrix.mul_assoc (R * U σ * S), ← Matrix.mul_assoc (R * U σ * S),
      hkey σ hσ]
    simp only [Matrix.mul_assoc]
  · intro σ hσ
    simp only
    rw [hH σ hσ, Matrix.mul_one, hRS]
  · intro a b
    have hrho : 0 < rho1 l :=
      Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
    obtain ⟨x, hx0, hx, hxb⟩ := exists_bound_lt (U g - 1) hrho hg
    have h3 : R * U g * S - 1 = R * (U g - 1) * S := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRS]
    simp only
    rw [h3]
    have := norm_mul_le (R * (U g - 1)) S (mul_nonneg zero_le_one hx0) zero_le_one
      (norm_mul_le R (U g - 1) zero_le_one hx0 (fun i j => (hR i j).2) hxb)
      (fun i j => (hS i j).2) a b
    exact lt_of_le_of_lt (by simpa using this) hx
  · set Pm := R * Dm⁻¹ with hPm
    have hsp : Submodule.span (PadicComplex l) (Set.range fun k => Pm.mulVec (e k)) = ⊤ := by
      have h3 : Submodule.span (PadicComplex l) (Set.range e) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank' (by simp)
      have h4 : (Set.range fun k => Pm.mulVec (e k)) = Pm.mulVecLin '' Set.range e := by
        rw [← Set.range_comp]; rfl
      rw [h4, ← Submodule.map_span, h3, Submodule.map_top, LinearMap.range_eq_top]
      intro y
      refine ⟨(Dm * S).mulVec y, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hsec, Matrix.one_mulVec]
    obtain ⟨κ, hκ⟩ := exists_sub_basis _ hsp
    refine ⟨fun k => Pm.mulVec (e (κ k)), fun k => u (κ k), hκ, fun k => hJ _ fun h0 => ?_, ?_⟩
    · apply hκ.ne_zero k
      have h3 : Pm * E = Pm := by
        calc Pm * E = R * e' * Dm⁻¹ := by
              rw [hPm, he']; simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
          _ = Pm := by rw [hRe]
      show Pm.mulVec (e (κ k)) = 0
      rw [← h3, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    · intro σ hσ k
      have h3 := hfix σ hσ (κ k)
      unfold twAct at h3 ⊢
      have hmap : (fun a => act σ (Pm.mulVec (e (κ k)) a)) =
          (Pm.map (act σ)).mulVec (fun a => act σ (e (κ k) a)) := by
        funext a
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      simp only
      rw [hmap, Matrix.mulVec_mulVec, ← heq σ hσ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, h3]
  · intro y hy
    refine ⟨Dm.mulVec (S.mulVec y), norm_mulVec_le _ _ hDi
      (norm_mulVec_le _ _ (fun i j => (hS i j).2) hy), ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hsec, Matrix.one_mulVec]
  · intro x hx
    have h3 : (l : PadicComplex l) • (R * Dm⁻¹).mulVec x =
        R.mulVec (((l : PadicComplex l) • Dm⁻¹).mulVec x) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [h3]
    exact norm_mulVec_le _ _ (fun i j => (hR i j).2) (norm_mulVec_le _ _ (fun i j => hDl i j) hx)
  · refine ⟨Dm * e' * S, ?_⟩
    calc Dm * e' * S * (R * Dm⁻¹) = Dm * (e' * S * R) * Dm⁻¹ := by simp only [Matrix.mul_assoc]
      _ = E := by rw [heSR, hDe, Matrix.mul_assoc, h1, Matrix.mul_one]
end GlobalTheory.TauFrame
