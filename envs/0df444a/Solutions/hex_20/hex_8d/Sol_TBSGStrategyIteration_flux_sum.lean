-- Prove2me | solution 1 for TBSGStrategyIteration.flux_sum
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:29:01.336186+00:00
-- url     : https://prove2.me/submissions/33a4321e-6a9e-4a9f-a478-ebe4a6729882

import Mathlib
import Definitions.hex_9a.hex_c8.Def_TBSGStrategyIteration_flux

open TBSGStrategyIteration

lemma tbsg_src_act {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (i : S) : G.src (π.act i) = i := by
  unfold Profile.act
  split_ifs with h
  · exact π.1.act_mem _
  · exact π.2.act_mem _

lemma tbsg_mulVec_bounds {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (v : S → ℝ) (h0 : ∀ j, 0 ≤ v j) (h1 : ∀ j, v j ≤ 1) :
    ∀ j, 0 ≤ π.transMat.mulVec v j ∧ π.transMat.mulVec v j ≤ 1 := by
  intro j
  simp only [Matrix.mulVec, dotProduct, Profile.transMat]
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (G.P_nonneg _ _) (h0 k), ?_⟩
  calc ∑ k, G.P (π.act j) k * v k ≤ ∑ k, G.P (π.act j) k :=
        Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (G.P_nonneg _ _) (h1 k)
    _ = 1 := G.P_sum_one _

lemma tbsg_pow_bounds {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (v : S → ℝ) (h0 : ∀ j, 0 ≤ v j) (h1 : ∀ j, v j ≤ 1)
    (k : ℕ) : ∀ j, 0 ≤ (π.transMat ^ k).mulVec v j ∧ (π.transMat ^ k).mulVec v j ≤ 1 := by
  induction k with
  | zero => intro j; simp [h0 j, h1 j]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact tbsg_mulVec_bounds π _ (fun j => (ih j).1) (fun j => (ih j).2)

lemma tbsg_pow_one {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (k : ℕ) :
    (π.transMat ^ k).mulVec (fun _ => (1 : ℝ)) = fun _ => 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext j
    simp only [Matrix.mulVec, dotProduct, Profile.transMat, mul_one]
    exact G.P_sum_one _

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (G : Game S A) (π : Profile G) :
    ∑ i, TBSGStrategyIteration.flux G π i = (Fintype.card S : ℝ) / (1 - G.γ) := by
  set v : S → S → ℝ := fun i k => if π.act k = π.act i then 1 else 0 with hv
  have hvsum : ∑ i, v i = fun _ => (1 : ℝ) := by
    funext k
    rw [Finset.sum_apply]
    have : ∀ i, v i k = if k = i then 1 else 0 := by
      intro i
      simp only [hv]
      by_cases h : k = i
      · simp [h]
      · have : π.act k ≠ π.act i := fun e => h (by
          have := congrArg G.src e; rwa [tbsg_src_act, tbsg_src_act] at this)
        simp [this, h]
    simp [this]
  have hsum : ∀ i, Summable fun k : ℕ => G.γ ^ k • (π.transMat ^ k).mulVec (v i) := by
    intro i
    rw [Pi.summable]
    intro j
    have h0 : ∀ j, 0 ≤ v i j := fun j => by simp only [hv]; split_ifs <;> norm_num
    have h1 : ∀ j, v i j ≤ 1 := fun j => by simp only [hv]; split_ifs <;> norm_num
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (pow_nonneg G.γ_pos.le _) (tbsg_pow_bounds π _ h0 h1 k j).1
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right (pow_nonneg G.γ_pos.le _) (tbsg_pow_bounds π _ h0 h1 k j).2
  have key : ∑ i, valueWith G (fun a => if a = π.act i then 1 else 0) π
      = fun _ => (1 - G.γ)⁻¹ := by
    unfold valueWith
    rw [← Summable.tsum_finsetSum (fun i _ => hsum i)]
    simp_rw [← Finset.smul_sum, ← Matrix.mulVec_sum]
    rw [hvsum]
    simp_rw [tbsg_pow_one]
    rw [(summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one).tsum_smul_const,
      tsum_geometric_of_lt_one G.γ_pos.le G.γ_lt_one]
    funext j; simp
  unfold flux
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_apply _ _ (fun i => valueWith G (fun a => if a = π.act i then 1 else 0) π)]
  rw [key]
  simp [div_eq_mul_inv]
