-- Prove2me | solution 1 for PCLAssort.lemma_7_zero_on_Nz
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:05:07.526478+00:00
-- url     : https://prove2.me/submissions/105de0da-6162-4f1b-8001-da1cad805791

import Mathlib
import Definitions.hex_a0.hex_87.Def_PCLAssort_PCLInstance
import Definitions.hex_50.hex_44.Def_PCLAssort_IsLPzOptimal

namespace PCLAssort.L7

open Finset

/-- `xiShare I z k l p = (r_p - z) * coef I k l p`. -/
noncomputable def coef {n : ℕ} (I : PCLInstance n) (k l p : Fin n) : ℝ :=
  I.v p ^ (1 / I.γ k l) / (I.v k ^ (1 / I.γ k l) + I.v l ^ (1 / I.γ k l)) ^ (1 - I.γ k l)

lemma xi_eq {n : ℕ} (I : PCLInstance n) (z : ℝ) (k l p : Fin n) :
    xiShare I z k l p = (I.r p - z) * coef I k l p := by
  unfold xiShare coef; ring

lemma coef_nonneg {n : ℕ} (I : PCLInstance n) (k l p : Fin n) : 0 ≤ coef I k l p := by
  unfold coef
  exact div_nonneg (Real.rpow_nonneg (I.v_nonneg p) _)
    (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (I.v_nonneg k) _)
      (Real.rpow_nonneg (I.v_nonneg l) _)) _)

lemma aux_le (a b γ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    a ^ (1 / γ) / (a ^ (1 / γ) + b ^ (1 / γ)) ^ (1 - γ) ≤ a := by
  set A := a ^ (1 / γ) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg ha _
  have hB0 : 0 ≤ b ^ (1 / γ) := Real.rpow_nonneg hb _
  rcases hA0.eq_or_lt with h | h
  · rw [← h]; simp [ha]
  · calc A / (A + b ^ (1 / γ)) ^ (1 - γ) ≤ A / A ^ (1 - γ) := by
          apply div_le_div_of_nonneg_left hA0 (Real.rpow_pos_of_pos h _)
          exact Real.rpow_le_rpow hA0 (by linarith) (by linarith)
      _ = A ^ γ := by
          have h' := Real.rpow_sub h 1 (1 - γ)
          rw [Real.rpow_one] at h'
          rw [← h']; congr 1; ring
      _ = a := by
          rw [hA, one_div, Real.rpow_inv_rpow ha hγ0.ne']

/-- Edges leaving a product `i` with `r_i < z` have nonpositive weight. -/
lemma weight_nonpos {n : ℕ} (I : PCLInstance n) (z : ℝ) (i : Fin n) (hi : I.r i - z < 0)
    (x : Option (Fin n)) : pclWeight I z (some i, x) ≤ 0 := by
  rcases x with _ | j
  · simp only [pclWeight, xi_eq]
    refine Finset.sum_nonpos fun k _ => ?_
    have := coef_nonneg I i k i
    have := coef_nonneg I k i i
    nlinarith
  · simp only [pclWeight, xi_eq]
    split_ifs with h
    · exact le_refl _
    · have h1 : coef I i j i ≤ I.v i :=
        aux_le _ _ _ (I.v_nonneg i) (I.v_nonneg j) (I.γ_pos i j h) (I.γ_le_one i j h)
      have h2 : coef I j i i ≤ I.v i := by
        unfold coef
        rw [add_comm]
        exact aux_le _ _ _ (I.v_nonneg i) (I.v_nonneg j) (I.γ_pos j i (Ne.symm h))
          (I.γ_le_one j i (Ne.symm h))
      have : 0 ≤ 2 * I.v i - coef I i j i - coef I j i i := by linarith
      nlinarith

/-- Membership of a vertex in `N_z`. -/
def InN {n : ℕ} (I : PCLInstance n) (z : ℝ) : Option (Fin n) → Prop
  | some i => I.r i - z < 0
  | none => False

end PCLAssort.L7

open PCLAssort PCLAssort.L7 Classical in
theorem solution {n : ℕ} (I : PCLInstance n) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (c z : ℝ) (p : (Option (Fin n) → ℝ) × (Option (Fin n) × Option (Fin n) → ℝ))
    (hp : IsLPzOptimal I s c z p) :
    ∃ q : (Option (Fin n) → ℝ) × (Option (Fin n) × Option (Fin n) → ℝ),
      IsLPzOptimal I s c z q ∧ (∀ i : Fin n, I.r i - z < 0 → q.1 (some i) = 0) ∧
        (∀ i : Fin n, 0 ≤ I.r i - z → q.1 (some i) = p.1 (some i)) ∧ q.1 none = p.1 none := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hopt⟩ := hp
  let q : (Option (Fin n) → ℝ) × (Option (Fin n) × Option (Fin n) → ℝ) :=
    (fun u => if InN I z u then 0 else p.1 u, fun e => if InN I z e.1 then 0 else p.2 e)
  have hq1le : ∀ u, q.1 u ≤ p.1 u := fun u => by
    show (if InN I z u then 0 else p.1 u) ≤ p.1 u
    split_ifs
    · exact h6 u
    · exact le_refl _
  have hq1nn : ∀ u, 0 ≤ q.1 u := fun u => by
    show 0 ≤ (if InN I z u then 0 else p.1 u)
    split_ifs
    · exact le_refl _
    · exact h6 u
  have hq1none : q.1 none = p.1 none := by
    show (if InN I z none then 0 else p.1 none) = p.1 none
    simp [InN]
  have hfeas : q ∈ LPzFeasible n s c := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun i => ?_, ?_, ?_, hq1nn, fun e he => ?_,
      fun e he => ?_⟩
    · show (if InN I z e.1 then 0 else p.2 e) ≤ (if InN I z e.1 then 0 else p.1 e.1)
      split_ifs
      · exact le_refl _
      · exact h1 e he
    · show (if InN I z e.1 then 0 else p.2 e) ≤ 1 - q.1 e.2
      have := hq1le e.2
      split_ifs
      · rcases e with ⟨a, _ | j⟩
        · simp [hq1none, h5]
        · have := h3 j; linarith
      · have := h2 e he; linarith
    · exact (hq1le _).trans (h3 i)
    · refine le_trans (Finset.sum_le_sum fun i _ => ?_) h4
      exact mul_le_mul_of_nonneg_left (hq1le _) (hs i)
    · rw [hq1none, h5]
    · show 0 ≤ (if InN I z e.1 then 0 else p.2 e)
      split_ifs
      · exact le_refl _
      · exact h7 e he
    · show (if InN I z e.1 then 0 else p.2 e) = 0
      split_ifs
      · rfl
      · exact h8 e he
  have hobj : LP9Objective (pclEdges n) (pclWeight I z) p ≤
      LP9Objective (pclEdges n) (pclWeight I z) q := by
    unfold LP9Objective
    refine Finset.sum_le_sum fun e he => ?_
    show pclWeight I z e * p.2 e ≤ pclWeight I z e * (if InN I z e.1 then 0 else p.2 e)
    split_ifs with hN
    · rcases e with ⟨_ | i, x⟩
      · exact absurd hN (by simp [InN])
      · have := weight_nonpos I z i hN x
        have := h7 _ he
        rw [mul_zero]; nlinarith
    · exact le_refl _
  refine ⟨q, ⟨hfeas, fun r hr => (hopt r hr).trans hobj⟩, fun i hi => ?_, fun i hi => ?_, hq1none⟩
  · show (if InN I z (some i) then 0 else p.1 (some i)) = 0
    simp [InN, hi]
  · show (if InN I z (some i) then 0 else p.1 (some i)) = p.1 (some i)
    simp [InN, not_lt.mpr hi]
