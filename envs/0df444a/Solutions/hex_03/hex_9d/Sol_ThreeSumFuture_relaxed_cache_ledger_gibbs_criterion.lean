-- Prove2me | solution 1 for ThreeSumFuture.relaxed_cache_ledger_gibbs_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:57:23.000292+00:00
-- url     : https://prove2.me/submissions/653eddeb-b636-4fb8-9b3e-6ab0c0162076

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

set_option maxHeartbeats 1200000

theorem solution {Q : Type} [Fintype Q] [Nontrivial Q]
    (cost : Q → ℝ) (bankLog w exponent : ℝ) (hw : 0 < w)
    (hc : 0 < (1 + w) * exponent - 2) :
    let c := (1 + w) * exponent - 2
    let H := fun p : Q → ℝ => ∑ i, Real.negMulLog (p i)
    let Z := ∑ i, Real.exp (-cost i / c)
    (∃ p : Q → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ 0 < H p ∧
      ∃ τ : ℝ, 2 * (bankLog + τ) < exponent * H p ∧
        2 * H p + (∑ i, p i * cost i) - 2 * w * τ < exponent * H p) ↔
    2 * w * bankLog < c * Real.log Z := by
  classical
  dsimp only
  let c := (1 + w) * exponent - 2
  let H := fun p : Q → ℝ => ∑ i, Real.negMulLog (p i)
  let Z := ∑ i, Real.exp (-cost i / c)
  let r := fun i : Q => Real.exp (-cost i / c) / Z
  have hc' : 0 < c := hc
  have hz : 0 < Z := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have hrpos (i : Q) : 0 < r i := div_pos (Real.exp_pos _) hz
  have hrtotal : (∑ i, r i) = 1 := by
    dsimp [r]
    rw [← sum_div, div_self hz.ne']
  have hrlt (i : Q) : r i < 1 := by
    obtain ⟨j, hj⟩ := exists_ne i
    have hne : (univ.erase i : Finset Q).Nonempty := ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
    have hpos : (0 : ℝ) < ∑ j ∈ univ.erase i, Real.exp (-cost j / c) :=
      sum_pos (fun _ _ => Real.exp_pos _) hne
    apply (div_lt_one hz).2
    unfold Z
    rw [← sum_erase_add _ _ (mem_univ i)]
    linarith
  have hrH : 0 < H r := by
    apply sum_pos _ univ_nonempty
    intro i _
    unfold Real.negMulLog
    have h := Real.log_neg (hrpos i) (hrlt i)
    nlinarith only [mul_pos (hrpos i) (neg_pos.mpr h)]
  have htangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
      Real.negMulLog x ≤ -x * Real.log y + y - x := by
    have hb := mul_le_mul_of_nonneg_left
      (Real.negMulLog_le_one_sub_self (div_nonneg hx hy.le)) hy.le
    have hmul : y * (x / y) = x := by field_simp
    have hid := Real.negMulLog_mul y (x / y)
    rw [hmul] at hid
    have hright : y * (1 - x / y) = y - x := by rw [mul_sub, mul_one, hmul]
    have hleft : y * Real.negMulLog (x / y) = Real.negMulLog x + x * Real.log y := by
      calc
        _ = Real.negMulLog x - (x / y) * Real.negMulLog y := by linarith only [hid]
        _ = _ := by unfold Real.negMulLog; field_simp; ring
    rw [hleft, hright] at hb
    linarith only [hb]
  have hlog (i : Q) : Real.log (r i) = -cost i / c - Real.log Z := by
    dsimp [r]
    rw [Real.log_div (Real.exp_ne_zero _) hz.ne', Real.log_exp]
  have hlogsum (p : Q → ℝ) (hp : (∑ i, p i) = 1) :
      (∑ i, p i * Real.log (r i)) = -(∑ i, p i * cost i) / c - Real.log Z := by
    calc
      _ = ∑ i, (-(p i * cost i) / c - p i * Real.log Z) := by
        apply sum_congr rfl
        intro i _
        rw [hlog]
        ring
      _ = _ := by rw [sum_sub_distrib, ← sum_div, ← sum_neg_distrib, ← sum_mul, hp, one_mul]
  have hprofile (p : Q → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1) :
      c * H p - (∑ i, p i * cost i) ≤ c * Real.log Z := by
    have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset Q)) => htangent (p i) (r i) (hp i) (hrpos i))
    have hcross : H p ≤ -(∑ i, p i * Real.log (r i)) := by
      simpa [H, sum_sub_distrib, sum_add_distrib, sum_neg_distrib,
        neg_mul, ht, hrtotal] using hh
    rw [hlogsum p ht] at hcross
    have hcanc : c * ((∑ i, p i * cost i) / c) = ∑ i, p i * cost i := by field_simp
    have hcross' : H p ≤ (∑ i, p i * cost i) / c + Real.log Z := by
      simpa only [neg_sub, neg_div, sub_neg_eq_add, add_comm] using hcross
    have hscaled := mul_le_mul_of_nonneg_left hcross' hc'.le
    rw [mul_add, hcanc] at hscaled
    linarith only [hscaled]
  have hoptim : c * H r - (∑ i, r i * cost i) = c * Real.log Z := by
    have heq : H r = -(∑ i, r i * Real.log (r i)) := by
      simp [H, Real.negMulLog, sum_neg_distrib, neg_mul]
    rw [hlogsum r hrtotal] at heq
    have hcanc : c * ((∑ i, r i * cost i) / c) = ∑ i, r i * cost i := by field_simp
    have heq' : H r = (∑ i, r i * cost i) / c + Real.log Z := by
      simpa only [neg_sub, neg_div, sub_neg_eq_add, add_comm] using heq
    have hscaled := congrArg (fun x => c*x) heq'
    change c * H r = c * ((∑ i, r i * cost i) / c + Real.log Z) at hscaled
    rw [mul_add, hcanc] at hscaled
    linarith only [hscaled]
  change (∃ p : Q → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ 0 < H p ∧
    ∃ τ : ℝ, 2 * (bankLog + τ) < exponent * H p ∧
      2 * H p + (∑ i, p i * cost i) - 2 * w * τ < exponent * H p) ↔
    2 * w * bankLog < c * Real.log Z
  constructor
  · rintro ⟨p,hp,ht,_,τ,hBank,hQuery⟩
    have hb := mul_lt_mul_of_pos_left hBank hw
    have hbudget : 2 * w * bankLog < c * H p - (∑ i, p i * cost i) := by
      dsimp [c]
      nlinarith only [hb,hQuery]
    exact hbudget.trans_le (hprofile p hp ht)
  · intro hbudget
    rw [← hoptim] at hbudget
    have hinterval :
        (2 * H r + (∑ i, r i * cost i) - exponent * H r) / (2 * w) <
          (exponent * H r - 2 * bankLog) / 2 := by
      apply (div_lt_iff₀ (show 0 < 2*w by positivity)).2
      have heq : (exponent * H r - 2 * bankLog) / 2 * (2*w) =
          w * (exponent * H r - 2 * bankLog) := by ring
      rw [heq]
      dsimp [c] at hbudget
      nlinarith only [hbudget]
    obtain ⟨τ,hτ₁,hτ₂⟩ := exists_between hinterval
    have h₁ := (div_lt_iff₀ (show 0 < 2*w by positivity)).mp hτ₁
    have h₂ := (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hτ₂
    exact ⟨r,fun i => (hrpos i).le,hrtotal,hrH,τ,by linarith only [h₂],by linarith only [h₁]⟩

