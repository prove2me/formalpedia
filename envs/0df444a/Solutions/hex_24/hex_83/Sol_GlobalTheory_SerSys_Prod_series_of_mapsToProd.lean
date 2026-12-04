-- Prove2me | solution 1 for GlobalTheory.SerSys.Prod.series_of_mapsToProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:20.913613+00:00
-- url     : https://prove2.me/submissions/60503461-5052-4b65-861c-d7de4fec1d80

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Theorems.hex_3f.hex_ba.Thm_GlobalTheory_SerSys_Prod_vanish
import Theorems.hex_17.hex_11.Thm_GlobalTheory_SerSys_Prod_has_of_eqv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_6d.Thm_GlobalTheory_GLp_Model_padicIntGL_smul_mem_principalCongruenceFixed
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_GLp_ParLabel_actK_single
import Theorems.hex_b7.hex_df.Thm_GlobalTheory_GLp_Supp_exists_dual_left
import Theorems.hex_91.hex_d7.Thm_GlobalTheory_GLp_Supp_exists_dual_right
import Theorems.hex_0b.hex_43.Thm_GlobalTheory_GLp_Supp_parZ_apply
import Theorems.hex_44.hex_37.Thm_GlobalTheory_GLp_Supp_red_parZ
import Theorems.hex_8d.hex_74.Thm_GlobalTheory_GLp_Supp_repK_alg
import Theorems.hex_71.hex_a0.Thm_GlobalTheory_GLp_Supp_repK_red
import Theorems.hex_1b.hex_b3.Thm_GlobalTheory_GLp_actK_single
import Theorems.hex_58.hex_69.Thm_GlobalTheory_GLp_exists_upper_mul_inc
import Theorems.hex_6a.hex_00.Thm_GlobalTheory_GLp_finite_group_acts_on_fixK1
import Theorems.hex_ca.hex_b4.Thm_GlobalTheory_GLp_padicIntGL_smul_mem_principalCongruenceFixed
import Theorems.hex_b8.hex_31.Thm_GlobalTheory_GLq_Opp_commute_AB
import Theorems.hex_2f.hex_66.Thm_GlobalTheory_GLq_Opp_eN_left
import Theorems.hex_63.hex_4d.Thm_GlobalTheory_GLq_Opp_vanish
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central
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
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
namespace GlobalTheory.SerSys.Prod
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
private theorem entN_eq_apply_of_lt {A : Type} [Zero A] {N : ℕ} (M : Matrix (Fin N) (Fin N) A) (i j : ℕ) (hi : i < N)
    (hj : j < N) : entN M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [entN, hi, hj]
variable {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
private theorem inc_apply_eq_algebraMap {n : ℕ} (k : GL (Fin n) ℤ_[g]) (i j : Fin n) :
    ((inc g n k : GL (Fin n) ℚ_[g]) : Matrix (Fin n) (Fin n) ℚ_[g]) i j =
      algebraMap ℤ_[g] ℚ_[g] ((k : Matrix (Fin n) (Fin n) ℤ_[g]) i j) := rfl
private theorem det_inc_eq_map_det {n : ℕ} (k : GL (Fin n) ℤ_[g]) :
    Matrix.GeneralLinearGroup.det (inc g n k) =
      Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom (Matrix.GeneralLinearGroup.det k) := by
  apply Units.ext
  show ((inc g n k : GL (Fin n) ℚ_[g]) : Matrix (Fin n) (Fin n) ℚ_[g]).det =
    algebraMap ℤ_[g] ℚ_[g] ((k : Matrix (Fin n) (Fin n) ℤ_[g]).det)
  rw [RingHom.map_det]
  rfl
private theorem levi_par_of_apply_eq_zero_of_lt {a b : ℕ} {V₀ W₀ W₁ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀]
    [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁] (π : Representation ℂ (GL (Fin (a + b)) ℚ_[g]) V₀)
    (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W₀) (ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W₁)
    (ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ) (Λ : V₀ →ₗ[ℂ] W₀ ⊗[ℂ] W₁) (h₁ : IsUnram ν₁) (h₂ : IsUnram ν₂)
    (hΛ : ∀ (p : GL (Fin (a + b)) ℚ_[g]) (x : GL (Fin a) ℚ_[g]) (y : GL (Fin b) ℚ_[g]),
      (∀ i j : Fin (a + b), (j : ℕ) < a → a ≤ (i : ℕ) → (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j = 0) →
      (∀ i j : Fin a, (x : Matrix (Fin a) (Fin a) ℚ_[g]) i j =
        entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j) →
      (∀ i j : Fin b, (y : Matrix (Fin b) (Fin b) ℚ_[g]) i j =
        entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) (a + i) (a + j)) →
      ∀ v, Λ (π p v) = ((ν₁ (Matrix.GeneralLinearGroup.det x) * ν₂ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) •
        TensorProduct.map (σ x) (ρ y) (Λ v))
    (x : GL (Fin a) ℤ_[g]) (B : Matrix (Fin a) (Fin b) ℤ_[g]) (y : GL (Fin b) ℤ_[g]) (w : V₀) :
    Λ (π (inc g (a + b) (parZ x B y)) w) = TensorProduct.map (σ (inc g a x)) (ρ (inc g b y)) (Λ w) := by
  have c1 : ∀ i j : Fin (a + b), (j : ℕ) < a → a ≤ (i : ℕ) →
      ((inc g (a + b) (parZ x B y) : GL (Fin (a + b)) ℚ_[g]) : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j = 0 := by
    intro i j hj hi
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
    rw [inc_apply_eq_algebraMap, parZ_apply]
    rcases s with s | s
    · simp at hi
      omega
    · rcases t with t | t
      · simp
      · simp at hj
  have c2 : ∀ i j : Fin a, ((inc g a x : GL (Fin a) ℚ_[g]) : Matrix (Fin a) (Fin a) ℚ_[g]) i j =
      entN ((inc g (a + b) (parZ x B y) : GL (Fin (a + b)) ℚ_[g]) : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j := by
    intro i j
    rw [entN_eq_apply_of_lt _ _ _ (Nat.lt_add_right b i.isLt) (Nat.lt_add_right b j.isLt)]
    have ei : (⟨i, Nat.lt_add_right b i.isLt⟩ : Fin (a + b)) = finSumFinEquiv (Sum.inl i) := Fin.ext (by simp)
    have ej : (⟨j, Nat.lt_add_right b j.isLt⟩ : Fin (a + b)) = finSumFinEquiv (Sum.inl j) := Fin.ext (by simp)
    rw [ei, ej, inc_apply_eq_algebraMap, inc_apply_eq_algebraMap, parZ_apply, Matrix.fromBlocks_apply₁₁]
  have c3 : ∀ i j : Fin b, ((inc g b y : GL (Fin b) ℚ_[g]) : Matrix (Fin b) (Fin b) ℚ_[g]) i j =
      entN ((inc g (a + b) (parZ x B y) : GL (Fin (a + b)) ℚ_[g]) : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g])
        (a + i) (a + j) := by
    intro i j
    rw [entN_eq_apply_of_lt _ _ _ (Nat.add_lt_add_left i.isLt a) (Nat.add_lt_add_left j.isLt a)]
    have ei : (⟨a + i, Nat.add_lt_add_left i.isLt a⟩ : Fin (a + b)) = finSumFinEquiv (Sum.inr i) := Fin.ext (by simp)
    have ej : (⟨a + j, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)) = finSumFinEquiv (Sum.inr j) := Fin.ext (by simp)
    rw [ei, ej, inc_apply_eq_algebraMap, inc_apply_eq_algebraMap, parZ_apply, Matrix.fromBlocks_apply₂₂]
  rw [hΛ _ _ _ c1 c2 c3 w, det_inc_eq_map_det, det_inc_eq_map_det, h₁, h₂, mul_one, Units.val_one, one_smul]
private theorem exists_blocks_entN_eq {a b : ℕ} (p : GL (Fin (a + b)) ℚ_[g])
    (hp : ∀ i j : Fin (a + b), j < i → (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j = 0) :
    ∃ (x : GL (Fin a) ℚ_[g]) (y : GL (Fin b) ℚ_[g]),
      (∀ i j : Fin a, (x : Matrix (Fin a) (Fin a) ℚ_[g]) i j =
        entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j) ∧
      (∀ i j : Fin b, (y : Matrix (Fin b) (Fin b) ℚ_[g]) i j =
        entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) (a + i) (a + j)) := by
  have hdiag : ∀ i, (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i i ≠ 0 := by
    have h1 : (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 p.isUnit).ne_zero
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => hp i j hij)] at h1
    exact fun i => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ _)
  let xm : Matrix (Fin a) (Fin a) ℚ_[g] := fun i j => entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j
  let ym : Matrix (Fin b) (Fin b) ℚ_[g] := fun i j =>
    entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) (a + i) (a + j)
  have hx : IsUnit xm.det := by
    have ht : xm.BlockTriangular id := by
      intro i j hij
      show entN _ _ _ = _
      rw [entN_eq_apply_of_lt _ _ _ (Nat.lt_add_right b i.isLt) (Nat.lt_add_right b j.isLt)]
      exact hp _ _ (by rw [Fin.mk_lt_mk]; exact hij)
    rw [Matrix.det_of_isUpperTriangular ht]
    refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    show entN _ _ _ ≠ 0
    rw [entN_eq_apply_of_lt _ _ _ (Nat.lt_add_right b i.isLt) (Nat.lt_add_right b i.isLt)]
    exact hdiag _
  have hy : IsUnit ym.det := by
    have ht : ym.BlockTriangular id := by
      intro i j hij
      show entN _ _ _ = _
      rw [entN_eq_apply_of_lt _ _ _ (Nat.add_lt_add_left i.isLt a) (Nat.add_lt_add_left j.isLt a)]
      exact hp _ _ (by rw [Fin.mk_lt_mk]; exact Nat.add_lt_add_left hij a)
    rw [Matrix.det_of_isUpperTriangular ht]
    refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    show entN _ _ _ ≠ 0
    rw [entN_eq_apply_of_lt _ _ _ (Nat.add_lt_add_left i.isLt a) (Nat.add_lt_add_left i.isLt a)]
    exact hdiag _
  exact ⟨Matrix.nonsingInvUnit xm hx, Matrix.nonsingInvUnit ym hy, fun i j => rfl, fun i j => rfl⟩
private theorem nonzero_lemma_7 {a b : ℕ} {V₀ W₀ W₁ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀]
    [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁] (π : Representation ℂ (GL (Fin (a + b)) ℚ_[g]) V₀)
    (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W₀) (ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W₁)
    (ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ) (Λ : V₀ →ₗ[ℂ] W₀ ⊗[ℂ] W₁)
    (hΛ : ∀ (p : GL (Fin (a + b)) ℚ_[g]) (x : GL (Fin a) ℚ_[g]) (y : GL (Fin b) ℚ_[g]),
      (∀ i j : Fin (a + b), (j : ℕ) < a → a ≤ (i : ℕ) → (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j = 0) →
      (∀ i j : Fin a, (x : Matrix (Fin a) (Fin a) ℚ_[g]) i j =
        entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) i j) →
      (∀ i j : Fin b, (y : Matrix (Fin b) (Fin b) ℚ_[g]) i j =
        entN (p : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[g]) (a + i) (a + j)) →
      ∀ v, Λ (π p v) = ((ν₁ (Matrix.GeneralLinearGroup.det x) * ν₂ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) •
        TensorProduct.map (σ x) (ρ y) (Λ v))
    (hπ : IsIrrRep π) (hΛ0 : Λ ≠ 0) (v0 : V₀) (hv0 : v0 ≠ 0) :
    ∃ k : GL (Fin (a + b)) ℤ_[g], Λ (π (inc g (a + b) k) v0) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let Z : Submodule ℂ V₀ := ⨅ h : GL (Fin (a + b)) ℚ_[g], LinearMap.ker (Λ ∘ₗ π h)
  have hmem : ∀ w, w ∈ Z ↔ ∀ h, Λ (π h w) = 0 := by
    intro w
    simp [Z, Submodule.mem_iInf]
  have hZ : ∀ h, ∀ w ∈ Z, π h w ∈ Z := by
    intro h w hw
    rw [hmem] at hw ⊢
    intro h'
    rw [← Module.End.mul_apply, ← map_mul]
    exact hw _
  rcases hπ.2 Z hZ with hb | ht
  · apply hv0
    have hv : v0 ∈ Z := by
      rw [hmem]
      intro h
      obtain ⟨p, k, hp, rfl⟩ := exists_upper_mul_inc g (a + b) h
      obtain ⟨x, y, hx, hy⟩ := exists_blocks_entN_eq p hp
      rw [map_mul, Module.End.mul_apply,
        hΛ p x y (fun i j hj hi => hp i j (by rw [Fin.lt_def]; omega)) hx hy, hcon k, map_zero, smul_zero]
    rw [hb] at hv
    exact (Submodule.mem_bot ℂ).1 hv
  · apply hΛ0
    refine LinearMap.ext fun w => ?_
    have hw : w ∈ Z := ht ▸ Submodule.mem_top
    have h1 := (hmem w).1 hw 1
    simpa using h1
end GlobalTheory.SerSys.Prod
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Prod
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
variable {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.SerSys.Prod
theorem _root_.solution (g : ℕ) [Fact g.Prime] (S : Sys g) (n a b : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) (W W' : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W) (ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W')
    (hπ : IsIrrRep π) (hM : MapsToProd π σ ρ) (F : (ZMod g)[X]) (hF : Has S π F) :
    ∃ f f', Has S σ f ∧ Has S ρ f' ∧ F = f * f' := by
  obtain ⟨hn, ν₁, ν₂, Λ, hν₁, hν₂, hΛ0, hΛ⟩ := hM
  subst hn
  obtain ⟨v, hv, hvF⟩ := hF
  obtain ⟨-, hfix⟩ := finite_group_acts_on_fixK1 g (a + b) V π
  set v0 := actK π (S.e (a + b) F) v with hv0def
  have hv0 : v0 ∈ fixK1 π := by
    rw [hv0def]
    simp only [actK, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ((hfix v hv).1 x)
  have hv0F : actK π (S.e (a + b) F) v0 = v0 := by
    rw [hv0def, ← (hfix v hv).2.2.2.1, S.idem]
  obtain ⟨k, hk⟩ := nonzero_lemma_7 π σ ρ ν₁ ν₂ Λ hΛ hπ hΛ0 v0 hvF
  have hv1 : π (inc g (a + b) k) v0 ∈ fixK1 π := padicIntGL_smul_mem_principalCongruenceFixed π hv0 k
  have hv1F : actK π (S.e (a + b) F) (π (inc g (a + b) k) v0) = π (inc g (a + b) k) v0 := by
    have e1 : π (inc g (a + b) k) v0 = actK π (single (red g (a + b) k) 1) v0 := by
      rw [actK_single, one_smul]
      exact (hfix v0 hv0).2.1 k
    rw [e1, ← (hfix v0 hv0).2.2.2.1, S.central, (hfix v0 hv0).2.2.2.1, hv0F]
  set u1 : fixK1 π := ⟨π (inc g (a + b) k) v0, hv1⟩ with hu1
  have hu1F : (repK π).asAlgebraHom (S.e (a + b) F) u1 = u1 :=
    Subtype.ext (by rw [repK_alg]; exact hv1F)
  set T0 : fixK1 π →ₗ[ℂ] W ⊗[ℂ] W' := Λ ∘ₗ (fixK1 π).subtype with hT0
  have hT0u1 : T0 u1 ≠ 0 := hk
  have hrad : ∀ (C : Matrix (Fin a) (Fin b) (ZMod g)),
      T0 ∘ₗ repK π (par finSumFinEquiv 1 C 1) = T0 := by
    intro C
    refine LinearMap.ext fun w => ?_
    have hr : red g (a + b) (parZ 1 (C.map fun c : ZMod g => ((c.val : ℕ) : ℤ_[g])) 1) =
        par finSumFinEquiv 1 C 1 := by
      rw [red_parZ, map_one, map_one]
      congr 1
      ext i j
      simp
    simp only [hT0, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [← hr, repK_red, levi_par_of_apply_eq_zero_of_lt π σ ρ ν₁ ν₂ Λ hν₁ hν₂ hΛ]
    simp
  have hN : ∀ w, T0 ((repK π).asAlgebraHom (eN g finSumFinEquiv) w) = T0 w :=
    eN_left finSumFinEquiv (repK π) T0 hrad
  have hTA : ∀ (P : W ⊗[ℂ] W' →ₗ[ℂ] W),
      (∀ (A : W →ₗ[ℂ] W) (y : W ⊗[ℂ] W'), P (TensorProduct.map A LinearMap.id y) = A (P y)) →
      ∀ x u, (P ∘ₗ T0) (repK π (inA finSumFinEquiv (red g a x)) u) = σ (inc g a x) ((P ∘ₗ T0) u) := by
    intro P hP x u
    have hr : red g (a + b) (parZ x 0 1) = inA finSumFinEquiv (red g a x) := by
      show _ = par _ _ _ _
      rw [red_parZ, map_one]
      congr 1
      ext i j
      simp
    have hρ1 : ρ (inc g b 1) = LinearMap.id := by rw [map_one, map_one]; rfl
    simp only [hT0, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [← hr, repK_red, levi_par_of_apply_eq_zero_of_lt π σ ρ ν₁ ν₂ Λ hν₁ hν₂ hΛ, hρ1, hP]
  have hTB : ∀ (P : W ⊗[ℂ] W' →ₗ[ℂ] W'),
      (∀ (A : W' →ₗ[ℂ] W') (y : W ⊗[ℂ] W'), P (TensorProduct.map LinearMap.id A y) = A (P y)) →
      ∀ y u, (P ∘ₗ T0) (repK π (inB finSumFinEquiv (red g b y)) u) = ρ (inc g b y) ((P ∘ₗ T0) u) := by
    intro P hP y u
    have hr : red g (a + b) (parZ 1 0 y) = inB finSumFinEquiv (red g b y) := by
      show _ = par _ _ _ _
      rw [red_parZ, map_one]
      congr 1
      ext i j
      simp
    have hσ1 : σ (inc g a 1) = LinearMap.id := by rw [map_one, map_one]; rfl
    simp only [hT0, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [← hr, repK_red, levi_par_of_apply_eq_zero_of_lt π σ ρ ν₁ ν₂ Λ hν₁ hν₂ hΛ, hσ1, hP]
  by_contra hno
  push Not at hno
  apply hT0u1
  obtain ⟨Ta, hTa⟩ := S.sum a
  obtain ⟨Tb, hTb⟩ := S.sum b
  have hterm : ∀ f₁ f₂, T0 ((repK π).asAlgebraHom (eN g finSumFinEquiv *
      mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) *
      mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂) * S.e (a + b) F) u1) = 0 := by
    intro f₁ f₂
    by_cases hF : F = f₁ * f₂
    · have e : eN g finSumFinEquiv * mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) *
          mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂) * S.e (a + b) F =
          eN g finSumFinEquiv * ((mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) *
          mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂)) * S.e (a + b) F) := by
        simp only [mul_assoc]
      rw [e, map_mul, Module.End.mul_apply, hN, map_mul, Module.End.mul_apply, hu1F]
      by_contra hz
      obtain ⟨P, hP0, hP⟩ := exists_dual_right _ hz
      obtain ⟨P', hP0', hP'⟩ := exists_dual_left _ hz
      have h1 : Has S σ f₁ := has_of_eqv S π σ (inA finSumFinEquiv) (P ∘ₗ T0) (hTA P hP) f₁
        ((repK π).asAlgebraHom (mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂)) u1) (by
          rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul]
          exact hP0)
      have h2 : Has S ρ f₂ := has_of_eqv S π ρ (inB finSumFinEquiv) (P' ∘ₗ T0) (hTB P' hP') f₂
        ((repK π).asAlgebraHom (mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁)) u1) (by
          rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
            ← (commute_AB (g := g) finSumFinEquiv (S.e a f₁) (S.e b f₂)).eq]
          exact hP0')
      exact hno f₁ f₂ h1 h2 hF
    · rw [vanish S (repK π) F f₁ f₂ hF u1, map_zero]
  have hone : (1 : MonoidAlgebra ℂ (Gn g (a + b))) = ∑ f₁ ∈ Ta, ∑ f₂ ∈ Tb,
      mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) * mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂) := by
    rw [← Finset.sum_mul_sum, ← map_sum (mapDomainAlgHom ℂ ℂ (inA (g := g) (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))))
      (S.e a) Ta, ← map_sum (mapDomainAlgHom ℂ ℂ (inB (g := g) (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))))
      (S.e b) Tb, hTa, hTb, map_one, map_one, one_mul]
  have hX : eN g finSumFinEquiv * 1 * S.e (a + b) F = ∑ f₁ ∈ Ta, ∑ f₂ ∈ Tb, eN g finSumFinEquiv *
      mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) *
      mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂) * S.e (a + b) F := by
    rw [hone, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    simp only [mul_assoc]
  have e1 : T0 u1 = T0 ((repK π).asAlgebraHom (eN g finSumFinEquiv * 1 * S.e (a + b) F) u1) := by
    rw [mul_one, map_mul, Module.End.mul_apply, hu1F, hN]
  have hsum : T0 u1 = ∑ f₁ ∈ Ta, ∑ f₂ ∈ Tb, T0 ((repK π).asAlgebraHom (eN g finSumFinEquiv *
      mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) *
      mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂) * S.e (a + b) F) u1) := by
    rw [e1, hX, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [map_sum, LinearMap.sum_apply, map_sum]
  rw [hsum]
  exact Finset.sum_eq_zero fun f₁ _ => Finset.sum_eq_zero fun f₂ _ => hterm f₁ f₂
end GlobalTheory.SerSys.Prod
