-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_implementation_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:48:57.343118+00:00
-- url     : https://prove2.me/submissions/c3c094e0-d901-47ae-b8b0-c414ffd8145d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_9f.hex_8a.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_linear_rate

namespace MImplErrC

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MImplErrC

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (δ : ℕ → J → ℝ) (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hpos : ∀ k j, 0 ≤ lam (k + 1) j)
    (himpl : ∀ k j, |lam (k + 1) j -
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))| ≤ δ k j) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - α * κ) * Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) + Real.sqrt (∑ j, δ k j ^ 2 / w j)) ∧
    (∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ (n - 1 - i) * Real.sqrt (∑ j, δ i j ^ 2 / w j)) ∧
    (0 < κ → ∀ Dbar : ℝ, (∀ k, Real.sqrt (∑ j, δ k j ^ 2 / w j) ≤ Dbar) →
      ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          Dbar / (1 - Real.sqrt (1 - α * κ))) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => exact hpos k j
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set s : ℕ → ℝ := fun k => Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) with hs
  set D : ℕ → ℝ := fun k => Real.sqrt (∑ j, δ k j ^ 2 / w j) with hD
  set nx : ℕ → J → ℝ := fun k j =>
    min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    with hnx
  have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  have one : ∀ k, s (k + 1) ≤ q * s k + D k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => min (hi j) (max (lo j)
        (l' j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l') - B j)))) n
    have h := section_7_price_corridor_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs hxs
      ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam' (fun j => hnn k j) (fun n j => rfl) 1
    have hl1 : lam' 1 = nx k := rfl
    have hl0 : lam' 0 = lam k := rfl
    rw [hl1, hl0, pow_one] at h
    have hA : Real.sqrt (∑ j, ((nx k j - ls j) / Real.sqrt (w j)) ^ 2) ≤ q * s k := by
      simp only [← hws]
      rw [hq, hs, ← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt h
    have hsplit : ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j =
        ∑ j, ((nx k j - ls j) / Real.sqrt (w j) + (lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 / w j ≤
        δ k j ^ 2 / w j := by
      intro j
      refine div_le_div_of_nonneg_right ?_ (hw j).le
      have h1 := himpl k j
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hB2 : Real.sqrt (∑ j, ((lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2) ≤ D k := by
      simp only [← hws]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
    have := MImplErrC.sqrt_sum_add_le (fun j => (nx k j - ls j) / Real.sqrt (w j))
      (fun j => (lam (k + 1) j - nx k j) / Real.sqrt (w j))
    change s (k + 1) ≤ _
    simp only [hs]
    rw [hsplit]
    linarith
  have unr : ∀ n, s n ≤ q ^ n * s 0 + ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * D i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := one n
      have h2 : q * s n ≤ q * (q ^ n * s 0 + ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * D i) :=
        mul_le_mul_of_nonneg_left ih hq0
      have hsum : ∑ i ∈ Finset.range (n + 1), q ^ (n + 1 - 1 - i) * D i =
          q * ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * D i + D n := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
          ring
        · simp
      change s (n + 1) ≤ q ^ (n + 1) * s 0 + ∑ i ∈ Finset.range (n + 1), q ^ (n + 1 - 1 - i) * D i
      rw [hsum]
      have e2 : q * (q ^ n * s 0 + ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * D i) + D n =
          q ^ (n + 1) * s 0 + (q * ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * D i + D n) := by ring
      linarith
  refine ⟨one, unr, fun hκ0 Dbar hD n => ?_⟩
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hDb : 0 ≤ Dbar := (Real.sqrt_nonneg _).trans (hD 0)
  have h1 := unr n
  have h2 : ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * D i ≤ Dbar * ∑ i ∈ Finset.range n, q ^ i := by
    rw [← Finset.sum_range_reflect (fun i => q ^ i) n, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hD i) (pow_nonneg hq0 _)
  have h3 : ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne, le_div_iff₀ (by linarith)]
    have : 0 ≤ q ^ n := pow_nonneg hq0 n
    have e : (q ^ n - 1) / (q - 1) * (1 - q) = 1 - q ^ n := by
      have hne : q - 1 ≠ 0 := (show q - 1 < 0 by linarith).ne
      rw [div_mul_eq_mul_div, div_eq_iff hne]
      ring
    rw [e]
    linarith
  have h4 : Dbar * ∑ i ∈ Finset.range n, q ^ i ≤ Dbar / (1 - q) := by
    calc Dbar * ∑ i ∈ Finset.range n, q ^ i ≤ Dbar * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left h3 hDb
      _ = Dbar / (1 - q) := by ring
  change s n ≤ q ^ n * s 0 + Dbar / (1 - q)
  linarith
