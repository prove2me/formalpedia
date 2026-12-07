-- Prove2me | solution 1 for OnlineSaddlePoint.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:03:37.036484+00:00
-- url     : https://prove2.me/submissions/fb1eafb4-583a-4c58-abcd-22a9af5a7cbd

import Mathlib
import Definitions.hex_38.hex_4f.Def_OnlineSaddlePoint_spRegret
import Definitions.hex_1d.hex_c2.Def_OnlineSaddlePoint_Supplement_restrictedSimplex
import Definitions.hex_4e.hex_7d.Def_OnlineSaddlePoint_Supplement_bilinearPayoff
import Definitions.hex_b9.hex_96.Def_OnlineSaddlePoint_Supplement_indRegretX
import Definitions.hex_fd.hex_e1.Def_OnlineSaddlePoint_Supplement_indRegretY
import Definitions.hex_88.hex_57.Def_OnlineSaddlePoint_Supplement_IsOnlineMatrixAlgorithm

open OnlineSaddlePoint
open OnlineSaddlePoint.Supplement

open OnlineSaddlePoint Filter Topology

/-- **Theorem 6 (no algorithm has sublinear SP-Regret and sublinear individual regrets).** Rivera
Cardoso, Wang, Xu, arXiv:1806.08301v3, Theorem 6, p.27: "Consider any algorithm that selects a
sequence of `x_t, y_t` pairs given the past payoff matrices `A₁, ..., A_{t−1}`. Consider the following
three objectives: `|∑_{t=1}^T x_tᵀA_t y_t − min_{x∈Δ_X} max_{y∈Δ_Y} ∑_{t=1}^T xᵀA_t y| = o(T)` (11),
`∑_{t=1}^T x_tᵀA_t y_t − min_{x∈Δ_X} ∑_{t=1}^T xᵀA_t y_t = o(T)` (12),
`max_{y∈Δ_Y} ∑_{t=1}^T x_tᵀA_t y − ∑_{t=1}^T x_tᵀA_t y_t = o(T)` (13). Then there exists an
(adversarially-chosen) sequence `A₁, A₂, ...` such that not all of (11), (12), and (13), are true."

**Formalization Note.** The adversary chooses one infinite sequence `A₁, A₂, …` (entries in
`[−1, 1]`, the §5 setting; "for all possible sequences of matrices `{A_t}` with bounded entries
between `[−1, 1]`", p.27) after the algorithm, and on it the three quantities are not all `o(T)`:
there is no `f` with `f(T)/T → 0` such that, for every horizon `T`, (11), (12) and (13) are all at
most `f(T)`. The quantity at horizon `T` is computed from `A₁, …, A_T` and the algorithm's plays for
horizon `T`. This implies the literal "not all of (11), (12), (13) are `o(T)`" (if all three were
`o(T)`, their maximum would be such an `f`), and also the negation of the uniform worst-case
guarantee assumed in the proof. The bounds on (12), (13) are one-sided (a stronger impossibility).
The algorithm is `IsOnlineMatrixAlgorithm` (deterministic, non-anticipating, may depend on `T`).
`d₁, d₂ ≥ 2` is added: with `d₂ = 1` (or `d₁ = 1`) one individual regret vanishes and the SP-Regret
equals the absolute value of the other, so Hedge (whose regret lies in `[0, O(√T)]`) makes all three
`o(T)`; the proof uses `d₁ = d₂ = 2`. Strategies are in `PiLp 1 (fun _ : Fin d => ℝ)`;
`Δ_X = restrictedSimplex d₁ 0`. -/
theorem solution {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (play : ℕ → (ℕ → Matrix (Fin d₁) (Fin d₂) ℝ) → ℕ →
      PiLp 1 (fun _ : Fin d₁ => ℝ) × PiLp 1 (fun _ : Fin d₂ => ℝ))
    (halg : IsOnlineMatrixAlgorithm play) :
    ∃ A : ℕ → Matrix (Fin d₁) (Fin d₂) ℝ, (∀ t i j, |A t i j| ≤ 1) ∧
      ¬ ∃ f : ℕ → ℝ, Tendsto (fun T : ℕ => f T / (T : ℝ)) atTop (𝓝 0) ∧
        ∀ T : ℕ,
          spRegret (bilinearPayoff A) (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) T
              (fun t => (play T A t).1) (fun t => (play T A t).2) ≤ f T ∧
            indRegretX (bilinearPayoff A) (restrictedSimplex d₁ 0) T
              (fun t => (play T A t).1) (fun t => (play T A t).2) ≤ f T ∧
            indRegretY (bilinearPayoff A) (restrictedSimplex d₂ 0) T
              (fun t => (play T A t).1) (fun t => (play T A t).2) ≤ f T := by
                classical
                obtain ⟨hX, hNA⟩ := halg
                have hsimp : ∀ {d : ℕ} (x : PiLp 1 (fun _ : Fin d => ℝ)), x ∈ restrictedSimplex d 0 →
                    (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ x i := by
                  intro d x hx
                  obtain ⟨hn, hpos⟩ := hx
                  refine ⟨?_, hpos⟩
                  rw [PiLp.norm_eq_of_L1] at hn
                  rw [← hn]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Real.norm_eq_abs, abs_of_nonneg (hpos i)]
                obtain ⟨s1, hs1⟩ : ∃ s1 : Fin d₁ → ℝ, s1 = fun i : Fin d₁ => if (i : ℕ) = 0 then (1:ℝ) else -1 := ⟨_, rfl⟩
                obtain ⟨s2, hs2⟩ : ∃ s2 : Fin d₂ → ℝ, s2 = fun i : Fin d₂ => if (i : ℕ) = 0 then (1:ℝ) else -1 := ⟨_, rfl⟩
                have hs1a : ∀ i, |s1 i| = 1 := by intro i; rw [hs1]; dsimp only; split_ifs <;> simp
                have hs2a : ∀ i, |s2 i| = 1 := by intro i; rw [hs2]; dsimp only; split_ifs <;> simp
                set i0 : Fin d₁ := ⟨0, by omega⟩ with hi0
                set i1 : Fin d₁ := ⟨1, by omega⟩ with hi1
                set j0 : Fin d₂ := ⟨0, by omega⟩ with hj0
                set j1 : Fin d₂ := ⟨1, by omega⟩ with hj1
                have hi01 : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
                have hj01 : j0 ≠ j1 := by simp [hj0, hj1, Fin.ext_iff]
                have hs1i0 : s1 i0 = 1 := by simp [hs1, hi0]
                have hs1i1 : s1 i1 = -1 := by simp [hs1, hi1]
                have hs2j0 : s2 j0 = 1 := by simp [hs2, hj0]
                have hs2j1 : s2 j1 = -1 := by simp [hs2, hj1]
                obtain ⟨AA, hAA⟩ : ∃ AA : (ℕ → Bool) → ℕ → Matrix (Fin d₁) (Fin d₂) ℝ,
                    AA = fun τ t => Matrix.of fun i j => if 3 * 4 ^ Nat.log 4 t ≤ t then
                      (if τ (Nat.log 4 t) then s2 j else 0) else s1 i * s2 j := ⟨_, rfl⟩
                obtain ⟨u, hu⟩ : ∃ u : PiLp 1 (fun _ : Fin d₁ => ℝ) → ℝ, u = fun x => ∑ i, x i * s1 i :=
                  ⟨_, rfl⟩
                obtain ⟨μ, hμ⟩ : ∃ μ : PiLp 1 (fun _ : Fin d₁ => ℝ) → ℝ, μ = fun x => ∑ i, x i := ⟨_, rfl⟩
                obtain ⟨v, hv⟩ : ∃ v : PiLp 1 (fun _ : Fin d₂ => ℝ) → ℝ, v = fun y => ∑ j, s2 j * y j :=
                  ⟨_, rfl⟩
                obtain ⟨coef, hcoef⟩ : ∃ coef : (ℕ → Bool) → ℕ → PiLp 1 (fun _ : Fin d₁ => ℝ) → ℝ,
                    coef = fun τ t x => if 3 * 4 ^ Nat.log 4 t ≤ t then
                      (if τ (Nat.log 4 t) then μ x else 0) else u x := ⟨_, rfl⟩
                have hpay : ∀ τ t x y, bilinearPayoff (AA τ) t x y = coef τ t x * v y := by
                  intro τ t x y
                  simp only [bilinearPayoff, hAA, hcoef, Matrix.of_apply, hu, hμ, hv]
                  split_ifs
                  · rw [Finset.sum_mul_sum]
                    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
                  · simp
                  · rw [Finset.sum_mul_sum]
                    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
                have hv1 : ∀ y ∈ restrictedSimplex d₂ 0, |v y| ≤ 1 := by
                  intro y hy
                  obtain ⟨hy1, hy0⟩ := hsimp y hy
                  rw [hv, ← hy1]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [abs_mul, hs2a, one_mul, abs_of_nonneg (hy0 j)]
                obtain ⟨e0, he0⟩ : ∃ e : PiLp 1 (fun _ : Fin d₂ => ℝ),
                    e = WithLp.toLp 1 (fun j => if j = j0 then (1:ℝ) else 0) := ⟨_, rfl⟩
                obtain ⟨e1, he1⟩ : ∃ e : PiLp 1 (fun _ : Fin d₂ => ℝ),
                    e = WithLp.toLp 1 (fun j => if j = j1 then (1:ℝ) else 0) := ⟨_, rfl⟩
                have he0m : e0 ∈ restrictedSimplex d₂ 0 := by
                  refine ⟨?_, ?_⟩
                  · rw [PiLp.norm_eq_of_L1, he0]
                    have hh : ∀ x : Fin d₂, ‖(WithLp.toLp 1 (fun j : Fin d₂ => if j = j0 then (1:ℝ) else 0)) x‖ = if x = j0 then 1 else 0 := by
                      intro x; rw [PiLp.toLp_apply]; split_ifs <;> simp
                    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                  · intro i; rw [he0, PiLp.toLp_apply]; split_ifs <;> norm_num
                have he1m : e1 ∈ restrictedSimplex d₂ 0 := by
                  refine ⟨?_, ?_⟩
                  · rw [PiLp.norm_eq_of_L1, he1]
                    have hh : ∀ x : Fin d₂, ‖(WithLp.toLp 1 (fun j : Fin d₂ => if j = j1 then (1:ℝ) else 0)) x‖ = if x = j1 then 1 else 0 := by
                      intro x; rw [PiLp.toLp_apply]; split_ifs <;> simp
                    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                  · intro i; rw [he1, PiLp.toLp_apply]; split_ifs <;> norm_num
                have hve0 : v e0 = 1 := by rw [hv, he0]; simp [hs2j0]
                have hve1 : v e1 = -1 := by rw [hv, he1]; simp [hs2j1]
                have hsup : ∀ c : ℝ, sSup ((fun y => c * v y) '' restrictedSimplex d₂ 0) = |c| := by
                  intro c
                  have hb : ∀ y ∈ restrictedSimplex d₂ 0, c * v y ≤ |c| := by
                    intro y hy
                    calc c * v y ≤ |c * v y| := le_abs_self _
                      _ = |c| * |v y| := abs_mul _ _
                      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left (hv1 y hy) (abs_nonneg _)
                      _ = |c| := mul_one _
                  have hbdd : BddAbove ((fun y => c * v y) '' restrictedSimplex d₂ 0) := by
                    refine ⟨|c|, ?_⟩
                    rintro _ ⟨y, hy, rfl⟩
                    exact hb y hy
                  apply le_antisymm
                  · apply csSup_le ⟨_, Set.mem_image_of_mem _ he0m⟩
                    rintro _ ⟨y, hy, rfl⟩
                    exact hb y hy
                  · have h0 := le_csSup hbdd (Set.mem_image_of_mem _ he0m)
                    have h1 := le_csSup hbdd (Set.mem_image_of_mem _ he1m)
                    simp only [hve0, hve1] at h0 h1
                    rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
                have hlog : ∀ t k : ℕ, 4 ^ k ≤ t → t < 4 * 4 ^ k → Nat.log 4 t = k := by
                  intro t k h1 h2
                  have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
                  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).2 ⟨h1, by rw [pow_succ]; omega⟩
                have hlogle : ∀ t k : ℕ, 1 ≤ t → t < 4 * 4 ^ k → Nat.log 4 t ≤ k := by
                  intro t k h1 h2
                  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega))
                obtain ⟨TT, hTT⟩ : ∃ TT : ℕ → ℕ, TT = fun k => 4 * 4 ^ k - 1 := ⟨_, rfl⟩
                have hTTk : ∀ k, TT k = 4 * 4 ^ k - 1 := fun k => by rw [hTT]
                obtain ⟨C, hC⟩ : ∃ C : (ℕ → Bool) → ℕ → ℝ, C = fun τ k =>
                    ∑ t ∈ Finset.Icc 1 (TT k), coef τ t (play (TT k) (AA τ) t).1 := ⟨_, rfl⟩
                obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ → ℝ, Kc = fun k =>
                    ∑ t ∈ Finset.Icc 1 (TT k), (if 3 * 4 ^ Nat.log 4 t ≤ t ∧ Nat.log 4 t = k then (1:ℝ) else 0) :=
                  ⟨_, rfl⟩
                have hG : ∀ (τ τ' : ℕ → Bool) (k : ℕ), (∀ j < k, τ j = τ' j) →
                    C τ' k = C τ k + ((if τ' k then (1:ℝ) else 0) - (if τ k then 1 else 0)) * Kc k := by
                  intro τ τ' k hτ
                  rw [hC, hKc]
                  dsimp only
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun t ht => ?_
                  have ht' := Finset.mem_Icc.mp ht
                  have hTk : TT k = 4 * 4 ^ k - 1 := by rw [hTT]
                  have hpk : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
                  by_cases hk : 3 * 4 ^ Nat.log 4 t ≤ t ∧ Nat.log 4 t = k
                  · have hm1 : μ (play (TT k) (AA τ) t).1 = 1 := by
                      rw [hμ]; exact (hsimp _ (hX _ _ t ht).1).1
                    have hm2 : μ (play (TT k) (AA τ') t).1 = 1 := by
                      rw [hμ]; exact (hsimp _ (hX _ _ t ht).1).1
                    simp only [hcoef, if_pos hk.1, if_pos hk]
                    rw [hk.2, hm1, hm2]
                    cases τ k <;> cases τ' k <;> norm_num
                  · have hplay : play (TT k) (AA τ') t = play (TT k) (AA τ) t := by
                      refine hNA _ _ _ t ht fun s' hs' => ?_
                      have hs'' := Finset.mem_Ico.mp hs'
                      rw [hAA]
                      dsimp only
                      by_cases hN : 3 * 4 ^ Nat.log 4 s' ≤ s'
                      · have hlt : Nat.log 4 s' < k := by
                          have hle := hlogle s' k hs''.1 (by omega)
                          rcases Nat.lt_or_eq_of_le hle with h | h
                          · exact h
                          · exfalso
                            rw [h] at hN
                            have := hlog t k (by omega) (by omega)
                            exact hk ⟨by rw [this]; omega, this⟩
                        simp only [if_pos hN, hτ _ hlt]
                      · simp only [if_neg hN]
                    rw [hplay, if_neg hk, mul_zero, add_zero]
                    simp only [hcoef]
                    by_cases hN : 3 * 4 ^ Nat.log 4 t ≤ t
                    · have hlt : Nat.log 4 t < k := by
                        have hle := hlogle t k ht'.1 (by omega)
                        rcases Nat.lt_or_eq_of_le hle with h | h
                        · exact h
                        · exact absurd ⟨hN, h⟩ hk
                      rw [if_pos hN, if_pos hN, hτ _ hlt]
                    · rw [if_neg hN, if_neg hN]
                have hcardP : ∀ k, (Finset.Icc 1 (TT k)).card = 4 * 4 ^ k - 1 := by
                  intro k; rw [Nat.card_Icc, hTTk]; omega
                have hcnt : ∀ k, (∑ t ∈ Finset.Icc 1 (TT k), (if 3 * 4 ^ Nat.log 4 t ≤ t then (1:ℝ) else 0)) + 1
                    ≤ ∑ t ∈ Finset.Icc 1 (TT k), (if 3 * 4 ^ Nat.log 4 t ≤ t then (0:ℝ) else 1) := by
                  intro k
                  have hpk : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
                  have hP : Finset.Ico (4 ^ k) (3 * 4 ^ k) ⊆ Finset.Icc 1 (TT k) := by
                    intro t ht
                    have := Finset.mem_Ico.mp ht
                    rw [Finset.mem_Icc, hTTk]; omega
                  have hPM : ∀ t ∈ Finset.Ico (4 ^ k) (3 * 4 ^ k), ¬ (3 * 4 ^ Nat.log 4 t ≤ t) := by
                    intro t ht
                    have := Finset.mem_Ico.mp ht
                    rw [hlog t k this.1 (by omega)]; omega
                  have hcard := Finset.card_sdiff_add_card_eq_card hP
                  rw [hcardP, Nat.card_Ico] at hcard
                  have hnat : (Finset.Icc 1 (TT k) \ Finset.Ico (4 ^ k) (3 * 4 ^ k)).card + 1
                      ≤ (Finset.Ico (4 ^ k) (3 * 4 ^ k)).card := by
                    rw [Nat.card_Ico]; omega
                  have hreal : ((Finset.Icc 1 (TT k) \ Finset.Ico (4 ^ k) (3 * 4 ^ k)).card : ℝ) + 1
                      ≤ (Finset.Ico (4 ^ k) (3 * 4 ^ k)).card := by exact_mod_cast hnat
                  rw [← Finset.sum_sdiff hP]
                  rw [Finset.sum_eq_zero (s := Finset.Ico (4 ^ k) (3 * 4 ^ k)) (fun t ht => if_neg (hPM t ht)),
                    add_zero]
                  have h1 : (∑ t ∈ Finset.Icc 1 (TT k) \ Finset.Ico (4 ^ k) (3 * 4 ^ k),
                      (if 3 * 4 ^ Nat.log 4 t ≤ t then (1:ℝ) else 0))
                      ≤ ((Finset.Icc 1 (TT k) \ Finset.Ico (4 ^ k) (3 * 4 ^ k)).card : ℝ) := by
                    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
                    exact Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
                  have h2 : ((Finset.Ico (4 ^ k) (3 * 4 ^ k)).card : ℝ) ≤
                      ∑ t ∈ Finset.Icc 1 (TT k), (if 3 * 4 ^ Nat.log 4 t ≤ t then (0:ℝ) else 1) := by
                    calc ((Finset.Ico (4 ^ k) (3 * 4 ^ k)).card : ℝ)
                        = ∑ t ∈ Finset.Ico (4 ^ k) (3 * 4 ^ k),
                            (if 3 * 4 ^ Nat.log 4 t ≤ t then (0:ℝ) else 1) := by
                          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
                          exact Finset.sum_congr rfl fun t ht => (if_neg (hPM t ht)).symm
                      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hP fun t _ _ => by split_ifs <;> norm_num
                  linarith
                have hKge : ∀ k, (4:ℝ) ^ k ≤ Kc k := by
                  intro k
                  have hpk : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
                  have hQ : Finset.Ico (3 * 4 ^ k) (4 * 4 ^ k) ⊆ Finset.Icc 1 (TT k) := by
                    intro t ht
                    have := Finset.mem_Ico.mp ht
                    rw [Finset.mem_Icc, hTTk]; omega
                  have hQN : ∀ t ∈ Finset.Ico (3 * 4 ^ k) (4 * 4 ^ k),
                      3 * 4 ^ Nat.log 4 t ≤ t ∧ Nat.log 4 t = k := by
                    intro t ht
                    have := Finset.mem_Ico.mp ht
                    have hl := hlog t k (by omega) this.2
                    rw [hl]; exact ⟨this.1, rfl⟩
                  rw [hKc]
                  calc (4:ℝ) ^ k = ((Finset.Ico (3 * 4 ^ k) (4 * 4 ^ k)).card : ℝ) := by
                        rw [Nat.card_Ico]
                        have : 4 * 4 ^ k - 3 * 4 ^ k = 4 ^ k := by omega
                        rw [this]; push_cast; ring
                    _ = ∑ t ∈ Finset.Ico (3 * 4 ^ k) (4 * 4 ^ k),
                          (if 3 * 4 ^ Nat.log 4 t ≤ t ∧ Nat.log 4 t = k then (1:ℝ) else 0) := by
                        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
                        exact Finset.sum_congr rfl fun t ht => (if_pos (hQN t ht)).symm
                    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hQ fun t _ _ => by split_ifs <;> norm_num
                have hV : ∀ (τ : ℕ → Bool) (k : ℕ), minimaxValue (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0)
                    (cumPayoff (bilinearPayoff (AA τ)) (TT k)) ≤ 0 := by
                  intro τ k
                  have hcum : ∀ x y, cumPayoff (bilinearPayoff (AA τ)) (TT k) x y
                      = (∑ t ∈ Finset.Icc 1 (TT k), coef τ t x) * v y := by
                    intro x y
                    simp only [cumPayoff, hpay, Finset.sum_mul]
                  have hfun : (fun x => sSup ((fun y => cumPayoff (bilinearPayoff (AA τ)) (TT k) x y) ''
                      restrictedSimplex d₂ 0)) = fun x => |∑ t ∈ Finset.Icc 1 (TT k), coef τ t x| := by
                    funext x
                    simp only [hcum]
                    exact hsup _
                  unfold minimaxValue
                  rw [hfun]
                  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ∑ t ∈ Finset.Icc 1 (TT k),
                      (if 3 * 4 ^ Nat.log 4 t ≤ t then (if τ (Nat.log 4 t) then (1:ℝ) else 0) else 0) := ⟨_, rfl⟩
                  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ t ∈ Finset.Icc 1 (TT k),
                      (if 3 * 4 ^ Nat.log 4 t ≤ t then (0:ℝ) else 1) := ⟨_, rfl⟩
                  have hn0 : 0 ≤ n := by
                    rw [hn]; exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
                  have hnm : n + 1 ≤ m := by
                    have := hcnt k
                    have hle : n ≤ ∑ t ∈ Finset.Icc 1 (TT k), (if 3 * 4 ^ Nat.log 4 t ≤ t then (1:ℝ) else 0) := by
                      rw [hn]; exact Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
                    rw [hm]; linarith
                  have hmpos : 0 < m := by linarith
                  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (1 - n / m) / 2 := ⟨_, rfl⟩
                  have hnm1 : n / m ≤ 1 := (div_le_one hmpos).2 (by linarith)
                  have hnm0 : 0 ≤ n / m := div_nonneg hn0 hmpos.le
                  have hl0 : 0 ≤ lam := by rw [hlam]; linarith
                  have hl1 : 0 ≤ 1 - lam := by rw [hlam]; linarith
                  obtain ⟨x0, hx0⟩ : ∃ x0 : PiLp 1 (fun _ : Fin d₁ => ℝ), x0 = WithLp.toLp 1
                      (fun i => if i = i0 then lam else if i = i1 then 1 - lam else 0) := ⟨_, rfl⟩
                  have hx0a : ∀ i, x0 i = if i = i0 then lam else if i = i1 then 1 - lam else 0 := by
                    intro i; rw [hx0, PiLp.toLp_apply]
                  have hx0i0 : x0 i0 = lam := by rw [hx0a, if_pos rfl]
                  have hx0i1 : x0 i1 = 1 - lam := by rw [hx0a, if_neg hi01.symm, if_pos rfl]
                  have hx0o : ∀ i, i ≠ i0 ∧ i ≠ i1 → x0 i = 0 := by
                    intro i hi; rw [hx0a, if_neg hi.1, if_neg hi.2]
                  have hux0 : u x0 = lam - (1 - lam) := by
                    rw [hu]; dsimp only
                    rw [Fintype.sum_eq_add i0 i1 hi01 (fun i hi => by rw [hx0o i hi, zero_mul]), hx0i0, hx0i1,
                      hs1i0, hs1i1]
                    ring
                  have hμx0 : μ x0 = 1 := by
                    rw [hμ]; dsimp only
                    rw [Fintype.sum_eq_add i0 i1 hi01 (fun i hi => hx0o i hi), hx0i0, hx0i1]
                    ring
                  have hx0m : x0 ∈ restrictedSimplex d₁ 0 := by
                    refine ⟨?_, ?_⟩
                    · rw [PiLp.norm_eq_of_L1, Fintype.sum_eq_add i0 i1 hi01
                        (fun i hi => by rw [hx0o i hi, norm_zero]), hx0i0, hx0i1, Real.norm_eq_abs,
                        Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_nonneg hl1]
                      ring
                    · intro i
                      rw [hx0a]
                      split_ifs <;> linarith
                  have hcs : ∑ t ∈ Finset.Icc 1 (TT k), coef τ t x0 = 0 := by
                    have : ∑ t ∈ Finset.Icc 1 (TT k), coef τ t x0 = n + (2 * lam - 1) * m := by
                      rw [hn, hm, Finset.mul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun t _ => ?_
                      simp only [hcoef, hux0, hμx0]
                      split_ifs <;> ring
                    rw [this, hlam]
                    field_simp
                    ring
                  have hbdd : BddBelow ((fun x => |∑ t ∈ Finset.Icc 1 (TT k), coef τ t x|) ''
                      restrictedSimplex d₁ 0) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _⟩
                  have := csInf_le hbdd (Set.mem_image_of_mem _ hx0m)
                  rw [hcs, abs_zero] at this
                  exact this
                obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → ℕ → Bool, p 0 = (fun _ => false) ∧ ∀ k, p (k + 1) =
                    Function.update (p k) k (decide (|C (Function.update (p k) k false) k| < (4:ℝ) ^ k / 2)) :=
                  ⟨fun k => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
                    (fun k q => Function.update q k (decide (|C (Function.update q k false) k| < (4:ℝ) ^ k / 2)))
                    k, rfl, fun k => rfl⟩
                obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Bool, σ = fun j => p (j + 1) j := ⟨_, rfl⟩
                have hF1 : ∀ k j, j < k → p k j = σ j := by
                  intro k
                  induction k with
                  | zero => intro j hj; omega
                  | succ k ih =>
                    intro j hj
                    rw [hpS k]
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
                    · rw [Function.update_of_ne (by omega)]; exact ih j h
                    · subst h; rw [hσ]; dsimp only; rw [hpS j]
                have hsig : ∀ k, (4:ℝ) ^ k / 2 ≤ |C σ k| := by
                  intro k
                  have hτσ : ∀ j < k, Function.update (p k) k false j = σ j := by
                    intro j hj
                    rw [Function.update_of_ne (by omega)]; exact hF1 k j hj
                  have hG' := hG _ σ k hτσ
                  rw [Function.update_self] at hG'
                  have hσk : σ k = decide (|C (Function.update (p k) k false) k| < (4:ℝ) ^ k / 2) := by
                    rw [hσ]; dsimp only; rw [hpS k, Function.update_self]
                  have hK := hKge k
                  have h4 : (0:ℝ) < 4 ^ k := by positivity
                  by_cases hlt : |C (Function.update (p k) k false) k| < (4:ℝ) ^ k / 2
                  · have : σ k = true := by rw [hσk]; exact decide_eq_true hlt
                    rw [this] at hG'
                    simp only [if_true, Bool.false_eq_true, if_false] at hG'
                    have := (abs_lt.mp hlt).1
                    rw [hG']
                    refine le_trans ?_ (le_abs_self _)
                    nlinarith
                  · have : σ k = false := by rw [hσk]; exact decide_eq_false hlt
                    rw [this] at hG'
                    simp only [Bool.false_eq_true, if_false, sub_zero, zero_mul, add_zero] at hG'
                    rw [hG']
                    exact not_lt.mp hlt
                refine ⟨AA σ, ?_, ?_⟩
                · intro t i j
                  rw [hAA]
                  simp only [Matrix.of_apply]
                  split_ifs
                  · rw [hs2a]
                  · simp
                  · rw [abs_mul, hs1a, hs2a, one_mul]
                · rintro ⟨f, hf, hb⟩
                  have hk2 : ∀ k, (4:ℝ) ^ k / 4 ≤ f (TT k) := by
                    intro k
                    obtain ⟨h1, -, h3⟩ := hb (TT k)
                    unfold spRegret at h1
                    unfold indRegretY at h3
                    have hfun : (fun y' => ∑ t ∈ Finset.Icc 1 (TT k),
                        bilinearPayoff (AA σ) t (play (TT k) (AA σ) t).1 y') = fun y' => C σ k * v y' := by
                      funext y'
                      rw [hC]
                      simp only [hpay, Finset.sum_mul]
                    rw [hfun, hsup] at h3
                    have := le_abs_self (∑ t ∈ Finset.Icc 1 (TT k), bilinearPayoff (AA σ) t
                        ((fun t => (play (TT k) (AA σ) t).1) t) ((fun t => (play (TT k) (AA σ) t).2) t) -
                        minimaxValue (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0)
                          (cumPayoff (bilinearPayoff (AA σ)) (TT k)))
                    have := hV σ k
                    have := hsig k
                    linarith
                  have hev := hf.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 16 by norm_num))
                  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
                  have hpN : N < 4 ^ N := Nat.lt_pow_self (by norm_num)
                  have hge : N ≤ TT N := by rw [hTTk]; omega
                  have h1 := hN (TT N) hge
                  have hcast : ((TT N : ℕ) : ℝ) + 1 = 4 * 4 ^ N := by
                    have : TT N + 1 = 4 * 4 ^ N := by rw [hTTk]; omega
                    exact_mod_cast this
                  have hpos : (0:ℝ) < (TT N : ℝ) := by
                    have : (1:ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
                    linarith
                  rw [div_lt_iff₀ hpos] at h1
                  have := hk2 N
                  linarith
