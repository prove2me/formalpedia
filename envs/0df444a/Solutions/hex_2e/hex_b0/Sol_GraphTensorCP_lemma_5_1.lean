-- Prove2me | solution 1 for GraphTensorCP.lemma_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T20:23:17.923671+00:00
-- url     : https://prove2.me/submissions/7446c557-b2df-4178-ac7c-3f3baab13c90
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_13.hex_e3.Def_mme_duality
import Definitions.hex_10.hex_e6.Def_mme_rank_bridge
import Theorems.hex_ad.hex_b9.Thm_GraphTensorCP_wt_blockMap_asymptoticRank_le
import Theorems.hex_f6.hex_f4.Thm_GraphTensorCP_theorem_4_10
import Theorems.hex_f2.hex_13.Thm_GraphTensorCP_lemma_2_28
import Theorems.hex_2d.hex_60.Thm_GraphTensorCP_lemma_2_25

universe u
open GraphTensorCP

private lemma lemma_5_1_nat {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (φ : Spec K n hn)
    (b : Fin n → ℕ) :
    4 * (∑ i, ∑ j, if i < j then (b i : ℝ) * (b j : ℝ) * specWeight φ i j else 0) ≤
      (∑ i, (b i : ℝ)) ^ 2 := by
  set A : ℕ := ∑ i : Fin n, b i
  by_cases hA : A ≤ 1
  · have hzero :
        (∑ i, ∑ j, if i < j then (b i : ℝ) * (b j : ℝ) * specWeight φ i j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · have hpair : b i + b j ≤ A := by
          dsimp [A]
          rw [← Finset.sum_pair hij.ne]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hmul0 : b i * b j = 0 := by
          by_cases hbi : b i = 0
          · simp [hbi]
          · have : b j = 0 := by omega
            simp [this]
        have hmulR : (b i : ℝ) * (b j : ℝ) = 0 := by exact_mod_cast hmul0
        rw [hmulR, zero_mul]
      · rfl
    rw [hzero, mul_zero]
    exact sq_nonneg _
  · have hA2 : 2 ≤ A := by omega
    let Q : Matrix (Fin n) (Fin n) ℕ := fun i j => if i = j then 1 else 2 ^ (b i * b j)
    have hQ : IsDimMatrix Q := by
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        change Q j i = Q i j
        dsimp [Q]
        by_cases hij : i = j
        · subst hij; rfl
        · rw [if_neg (Ne.symm hij), if_neg hij, mul_comm]
      · intro i j
        dsimp [Q]
        split_ifs
        · exact le_rfl
        · exact Nat.one_le_pow _ 2 (by decide)
      · intro i
        simp [Q]
    have haR_le :
        MME.tensorAsymptoticRank (wt K Q) ≤
          MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin A)) 2)) :=
      GraphTensorCP_wt_blockMap_asymptoticRank_le b hA2
    have hphi_val := ((lemma_2_25 hn φ).2.2.1 Q hQ).2
    have hphi_le :
        φ (MME.TensorQ.toQ (wt K Q)) ≤ MME.tensorAsymptoticRank (wt K Q) := by
      rw [MME.TensorQ.tensorAsymptoticRank_eq hn (wt K Q)]
      exact MME.StrassenPreorder.eval_le_asymptoticRank
        (MME.TensorQ.tensorStrassen K n hn) (MME.TensorQ.toQ (wt K Q)) φ
    have hphi_pos : 0 < φ (MME.TensorQ.toQ (wt K Q)) := by
      rw [hphi_val]
      exact Real.rpow_pos_of_pos zero_lt_two _
    have haR_pos : 0 < MME.tensorAsymptoticRank (wt K Q) := lt_of_lt_of_le hphi_pos hphi_le
    have hlog_le :
        Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ≤ (A : ℝ) ^ 2 / 4 := by
      have h1 :
          Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ≤
            Real.logb 2 (MME.tensorAsymptoticRank
              (wt K (graphDim (⊤ : SimpleGraph (Fin A)) 2))) := by
        dsimp [Real.logb]
        exact div_le_div_of_nonneg_right (Real.log_le_log haR_pos haR_le)
          (Real.log_pos one_lt_two).le
      exact h1.trans (theorem_4_10 hA2).2
    rw [← (lemma_2_28 hn).1 Q hQ] at hlog_le
    have hbdd :
        BddAbove (Set.range (fun ψ : Spec K n hn =>
          ∑ i, ∑ j, if i < j then logWeight Q i j * specWeight ψ i j else 0)) := by
      refine ⟨∑ i, ∑ j, if i < j then logWeight Q i j else 0, ?_⟩
      rintro _ ⟨ψ, rfl⟩
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · have hW : 0 ≤ logWeight Q i j := by
          dsimp [logWeight]
          exact Real.logb_nonneg one_lt_two (by exact_mod_cast hQ.2.1 i j)
        have hP := (lemma_2_25 hn ψ).1 i j hij
        nlinarith
      · exact le_rfl
    have hφ_le :
        (∑ i, ∑ j, if i < j then logWeight Q i j * specWeight φ i j else 0) ≤
          (A : ℝ) ^ 2 / 4 :=
      (le_ciSup hbdd φ).trans hlog_le
    have hsum_eq :
        (∑ i, ∑ j, if i < j then (b i : ℝ) * (b j : ℝ) * specWeight φ i j else 0) =
          ∑ i, ∑ j, if i < j then logWeight Q i j * specWeight φ i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · have hlogW : logWeight Q i j = (b i : ℝ) * (b j : ℝ) := by
          simp only [logWeight, Q, if_neg hij.ne, Nat.cast_pow, Nat.cast_ofNat]
          rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
          push_cast; rfl
        rw [hlogW]
      · rfl
    have hAR_eq : (A : ℝ) = ∑ i : Fin n, (b i : ℝ) := by dsimp [A]; push_cast; rfl
    rw [hsum_eq]
    rw [hAR_eq] at hφ_le
    linarith

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (φ : Spec K n hn) (a : Fin n → ℝ)
    (ha : 0 ≤ a) :
    4 * (∑ i, ∑ j, if i < j then a i * a j * specWeight φ i j else 0) ≤ (∑ i, a i) ^ 2 := by
  have hseq : ∀ m : ℕ, 1 ≤ m →
      4 * (∑ i, ∑ j, if i < j then
        ((Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) *
        ((Nat.floor ((m : ℝ) * a j) : ℝ) / (m : ℝ)) * specWeight φ i j else 0) ≤
      (∑ i, (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) ^ 2 := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    let b : Fin n → ℕ := fun i => Nat.floor ((m : ℝ) * a i)
    have hdiv := div_le_div_of_nonneg_right (lemma_5_1_nat hn φ b) (sq_nonneg (m : ℝ))
    have hlhs :
        (4 * ∑ i, ∑ j, if i < j then (b i : ℝ) * (b j : ℝ) * specWeight φ i j else 0) /
          (m : ℝ) ^ 2 =
        4 * ∑ i, ∑ j, if i < j then
          ((b i : ℝ) / (m : ℝ)) * ((b j : ℝ) / (m : ℝ)) * specWeight φ i j else 0 := by
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · field_simp [hm_pos.ne']
      · simp
    have hrhs : (∑ i, (b i : ℝ)) ^ 2 / (m : ℝ) ^ 2 = (∑ i, (b i : ℝ) / (m : ℝ)) ^ 2 := by
      rw [← div_pow, Finset.sum_div]
    rwa [hlhs, hrhs] at hdiv
  have hcoord_tend : ∀ i : Fin n,
      Filter.Tendsto (fun m : ℕ => (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ))
        Filter.atTop (nhds (a i)) := by
    intro i
    have hlow : Filter.Tendsto (fun m : ℕ => a i - ((m : ℝ))⁻¹) Filter.atTop (nhds (a i - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      ((Filter.eventually_ge_atTop 1).mono fun m hm => ?_)
      ((Filter.eventually_ge_atTop 1).mono fun m hm => ?_)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hgt := Nat.lt_floor_add_one ((m : ℝ) * a i)
      rw [le_div_iff₀ hm_pos, sub_mul, inv_mul_cancel₀ hm_pos.ne']
      linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ hm_pos]
      exact (Nat.floor_le (mul_nonneg hm_pos.le (ha i))).trans_eq (mul_comm _ _)
  have hlhs_tend : Filter.Tendsto
      (fun m : ℕ => 4 * ∑ i, ∑ j, if i < j then
        ((Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) *
        ((Nat.floor ((m : ℝ) * a j) : ℝ) / (m : ℝ)) * specWeight φ i j else 0)
      Filter.atTop
      (nhds (4 * ∑ i, ∑ j, if i < j then a i * a j * specWeight φ i j else 0)) :=
    tendsto_const_nhds.mul <| tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => by
      by_cases hij : i < j
      · simp only [if_pos hij]
        exact ((hcoord_tend i).mul (hcoord_tend j)).mul tendsto_const_nhds
      · simp only [if_neg hij]
        exact tendsto_const_nhds
  have hrhs_tend : Filter.Tendsto
      (fun m : ℕ => (∑ i, (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) ^ 2)
      Filter.atTop (nhds ((∑ i, a i) ^ 2)) :=
    (tendsto_finsetSum _ fun i _ => hcoord_tend i).pow 2
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    ((Filter.eventually_ge_atTop 1).mono hseq)
