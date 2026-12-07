-- Prove2me | solution 1 for syracuse_low_return_record_rows
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T20:19:12.457382+00:00
-- url     : https://prove2.me/submissions/f0f999dd-00cc-4a50-833d-98d9cf4d7bbd

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

namespace LRPAux

lemma runWord_constant (m b : ℕ) :
    syracuseAffineConstant (List.replicate m 1 ++ [b + 1]) + 2 ^ (m + 1) = 3 ^ (m + 1) := by
  induction m with
  | zero => norm_num [syracuseAffineConstant]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [syracuseAffineConstant, List.length_append, List.length_replicate,
      List.length_singleton, pow_one]
    rw [pow_succ 2 (m + 1), pow_succ 3 (m + 1)]
    omega

/-- One run `1^m (b+1)` from `X` to `Y`: the factored identity. -/
lemma run_factor {m b X Y : ℕ}
    (hrun : 2 ^ (List.replicate m 1 ++ [b + 1]).sum * Y =
      3 ^ (List.replicate m 1 ++ [b + 1]).length * X +
        syracuseAffineConstant (List.replicate m 1 ++ [b + 1])) :
    2 ^ (m + 1) * (2 ^ b * Y + 1) = 3 ^ (m + 1) * (X + 1) := by
  have hsum : (List.replicate m 1 ++ [b + 1]).sum = m + b + 1 := by
    simp [Nat.add_assoc]
  have hlength : (List.replicate m 1 ++ [b + 1]).length = m + 1 := by simp
  rw [hsum, hlength] at hrun
  have hoffset := runWord_constant m b
  have hsplit : 2 ^ (m + b + 1) = 2 ^ (m + 1) * 2 ^ b := by
    rw [show m + b + 1 = (m + 1) + b by omega, pow_add]
  calc 2 ^ (m + 1) * (2 ^ b * Y + 1) = 2 ^ (m + b + 1) * Y + 2 ^ (m + 1) := by
        rw [hsplit]; ring
    _ = (3 ^ (m + 1) * X + syracuseAffineConstant (List.replicate m 1 ++ [b + 1])) +
          2 ^ (m + 1) := by rw [hrun]
    _ = 3 ^ (m + 1) * X + 3 ^ (m + 1) := by omega
    _ = 3 ^ (m + 1) * (X + 1) := by ring

/-- The rows of a run are at most `log₂ (X + 1)`, and the next entry grows by at most
`(3/2)^(m+1)`: `log₂ (Y + 1) ≤ δ log₂ (X + 1)`. -/
lemma run_step {m b X Y : ℕ}
    (hrun : 2 ^ (List.replicate m 1 ++ [b + 1]).sum * Y =
      3 ^ (List.replicate m 1 ++ [b + 1]).length * X +
        syracuseAffineConstant (List.replicate m 1 ++ [b + 1])) :
    ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((X : ℝ) + 1) ∧
      Real.logb 2 ((Y : ℝ) + 1) ≤ Real.logb 2 3 * Real.logb 2 ((X : ℝ) + 1) := by
  have hf := run_factor hrun
  have hcop : Nat.Coprime (2 ^ (m + 1)) (3 ^ (m + 1)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    norm_num
  have hdvd : 2 ^ (m + 1) ∣ X + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨2 ^ b * Y + 1, hf.symm⟩
  have hpow : 2 ^ (m + 1) ≤ X + 1 := Nat.le_of_dvd (by omega) hdvd
  have hX1 : (0 : ℝ) < (X : ℝ) + 1 := by positivity
  have hY1 : (0 : ℝ) < (Y : ℝ) + 1 := by positivity
  have hrows : ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((X : ℝ) + 1) := by
    have h2 : ((2 : ℝ) ^ (m + 1)) ≤ (X : ℝ) + 1 := by exact_mod_cast hpow
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    simpa using this
  refine ⟨hrows, ?_⟩
  -- 2^(m+1) (Y+1) ≤ 3^(m+1) (X+1)
  have hle : 2 ^ (m + 1) * (Y + 1) ≤ 3 ^ (m + 1) * (X + 1) := by
    rw [← hf]
    apply Nat.mul_le_mul_left
    have : Y ≤ 2 ^ b * Y := Nat.le_mul_of_pos_left Y (by positivity)
    omega
  have hleR : (2 : ℝ) ^ (m + 1) * ((Y : ℝ) + 1) ≤ 3 ^ (m + 1) * ((X : ℝ) + 1) := by
    exact_mod_cast hle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hleR
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  have hδ : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  have h3 : ((m + 1 : ℕ) : ℝ) * (Real.logb 2 3 - 1) ≤
      Real.logb 2 ((X : ℝ) + 1) * (Real.logb 2 3 - 1) :=
    mul_le_mul_of_nonneg_right hrows (by linarith)
  nlinarith

end LRPAux

open LRPAux in
/-- Low-return record inequality for an arc of `r` runs.  The run entries `X 0, …, X r` are linked
by the run identities `2 ^ (sum u) * X (i+1) = 3 ^ |u| * X i + C u` for `u = (1^(m i), b i + 1)`.
If `X 0 ≤ B` and `S` is the number of fresh records `X q > X k` (all `k < q`) among `1 ≤ q < r`,
then the odd-row mass `N = ∑ (m i + 1)` satisfies `N ≤ log₂ (B + 1) * r * δ ^ S`, `δ = log₂ 3`. -/
theorem solution (X m b : ℕ → ℕ) (r B : ℕ)
    (hstart : X 0 ≤ B)
    (hrun : ∀ i < r,
      2 ^ (List.replicate (m i) 1 ++ [b i + 1]).sum * X (i + 1) =
        3 ^ (List.replicate (m i) 1 ++ [b i + 1]).length * X i +
          syracuseAffineConstant (List.replicate (m i) 1 ++ [b i + 1])) :
    ((∑ i ∈ Finset.range r, (m i + 1) : ℕ) : ℝ) ≤
      Real.logb 2 ((B : ℝ) + 1) * (r : ℝ) *
        (Real.logb 2 3) ^ ((Finset.Ico 1 r).filter (fun q => ∀ k < q, X k < X q)).card := by
  classical
  have hδ : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  set δ := Real.logb 2 3 with hδdef
  set U : ℕ → ℝ := fun i => Real.logb 2 ((X i : ℝ) + 1) with hU
  have hU0 : ∀ i, 0 ≤ U i := fun i => by
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ X i := by positivity
    linarith
  have hstep : ∀ i < r, U (i + 1) ≤ δ * U i := fun i hi => (run_step (hrun i hi)).2
  have hrows : ∀ i < r, ((m i + 1 : ℕ) : ℝ) ≤ U i := fun i hi => (run_step (hrun i hi)).1
  set P : ℕ → Prop := fun q => ∀ k < q, X k < X q with hP
  set S : ℕ → ℕ := fun i => ((Finset.Icc 1 i).filter P).card with hS
  have hSsucc : ∀ i, S (i + 1) = S i + (if P (i + 1) then 1 else 0) := by
    intro i
    simp only [hS, Finset.card_filter]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hSmono : ∀ k i, k ≤ i → S k ≤ S i := by
    intro k i hki
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, le_trans hq.1.2 hki⟩, hq.2⟩
  -- record profile
  have hprof : ∀ i, i < r → U i ≤ U 0 * δ ^ (S i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp [hS]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj : j < r := by omega
        by_cases hrec : P (j + 1)
        · rw [hSsucc, if_pos hrec, pow_succ]
          have hih := ih j (by omega) hj
          calc U (j + 1) ≤ δ * U j := hstep j hj
            _ ≤ δ * (U 0 * δ ^ (S j)) := mul_le_mul_of_nonneg_left hih (by linarith)
            _ = U 0 * (δ ^ (S j) * δ) := by ring
            _ = _ := by ring
        · rw [hSsucc, if_neg hrec, add_zero]
          simp only [hP, not_forall, not_lt] at hrec
          obtain ⟨k, hk, hXk⟩ := hrec
          have hUk : U (j + 1) ≤ U k := by
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            have : (X (j + 1) : ℝ) ≤ X k := by exact_mod_cast hXk
            linarith
          have hihk := ih k (by omega) (by omega)
          calc U (j + 1) ≤ U k := hUk
            _ ≤ U 0 * δ ^ (S k) := hihk
            _ ≤ U 0 * δ ^ (S j) := by
              apply mul_le_mul_of_nonneg_left _ (hU0 0)
              exact pow_le_pow_right₀ hδ (hSmono k j (by omega))
  have hdepth : ∀ i, i < r → S i ≤ ((Finset.Ico 1 r).filter P).card := by
    intro i hi
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 hi⟩, hq.2⟩
  have hU0B : U 0 ≤ Real.logb 2 ((B : ℝ) + 1) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (X 0 : ℝ) ≤ B := by exact_mod_cast hstart
    linarith
  have heach : ∀ i ∈ Finset.range r, ((m i + 1 : ℕ) : ℝ) ≤
      Real.logb 2 ((B : ℝ) + 1) * δ ^ ((Finset.Ico 1 r).filter P).card := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    calc ((m i + 1 : ℕ) : ℝ) ≤ U i := hrows i hir
      _ ≤ U 0 * δ ^ (S i) := hprof i hir
      _ ≤ U 0 * δ ^ ((Finset.Ico 1 r).filter P).card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hδ (hdepth i hir)) (hU0 0)
      _ ≤ _ := mul_le_mul_of_nonneg_right hU0B (by positivity)
  calc ((∑ i ∈ Finset.range r, (m i + 1) : ℕ) : ℝ)
      = ∑ i ∈ Finset.range r, ((m i + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ Finset.range r, Real.logb 2 ((B : ℝ) + 1) * δ ^ ((Finset.Ico 1 r).filter P).card :=
        Finset.sum_le_sum heach
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
