-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_diminishing_steps_flow_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:44:55.389931+00:00
-- url     : https://prove2.me/submissions/26bfd18d-5c88-49ee-9f8b-f45d53a79467

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a9.hex_9a.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step_ergodic
import Theorems.hex_54.hex_fb.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step_summable

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : c * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
        ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2) / (μ * c * Real.sqrt n) ∧
      ∃ k < n, ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2) / (μ * c * Real.sqrt n) := by
  intro n hn A xbar
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun k : ℕ => c / Real.sqrt ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hαk : ∀ k, α k = c / Real.sqrt ((k : ℝ) + 1) := fun k => by rw [hαdef]
  have hsq1 : ∀ k : ℕ, 1 ≤ Real.sqrt ((k : ℝ) + 1) := fun k => by
    rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hα : ∀ k, 0 < α k := fun k => by
    rw [hαk]; exact div_pos hc (lt_of_lt_of_le one_pos (hsq1 k))
  have hC0 : 0 ≤ ∑ j, ∑ ip, g j ip ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hαle : ∀ k, α k ≤ c := fun k => by
    rw [hαk, div_le_iff₀ (lt_of_lt_of_le one_pos (hsq1 k))]
    nlinarith [hsq1 k]
  have hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ := fun k =>
    (mul_le_mul_of_nonneg_right (hαle k) hC0).trans hcC
  have hstep' : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))) := by
    intro k j; rw [hαk]; exact hstep k j
  have hS' : ∀ n, ∑ k ∈ Finset.range n, α k *
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S := by
    intro n; simp only [hαk]; exact hS n
  have hAeq : A = ∑ k ∈ Finset.range n, α k := by simp only [A, hαk]
  have hxeq : xbar = fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) /
      ∑ k ∈ Finset.range n, α k := by
    funext ip; simp only [xbar, hαk, A]
  -- the accumulated step is at least c √n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hAlow : c * Real.sqrt n ≤ A := by
    have hterm : ∀ k ∈ Finset.range n, c / Real.sqrt n ≤ α k := by
      intro k hk
      rw [hαk]
      have hk' : (k : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.1 hk; exact_mod_cast this
      exact div_le_div_of_nonneg_left hc.le (lt_of_lt_of_le one_pos (hsq1 k))
        (Real.sqrt_le_sqrt hk')
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hAeq] at h
    have e : (n : ℝ) * (c / Real.sqrt n) = c * Real.sqrt n := by
      rw [mul_div_assoc', div_eq_iff hsn.ne']
      rw [mul_assoc, Real.mul_self_sqrt hnpos.le]; ring
    linarith
  have hR0 : 0 ≤ ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2) := by positivity
  have hden : 0 < μ * c * Real.sqrt n := by positivity
  have key : ∀ E : ℝ, 0 ≤ E →
      A * μ * E ≤ ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2) →
      E ≤ ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2) / (μ * c * Real.sqrt n) := by
    intro E hE h
    rw [le_div_iff₀ hden]
    have h2 : c * Real.sqrt n * (μ * E) ≤ A * (μ * E) :=
      mul_le_mul_of_nonneg_right hAlow (mul_nonneg hμ.le hE)
    have e1 : E * (μ * c * Real.sqrt n) = c * Real.sqrt n * (μ * E) := by ring
    have e2 : A * (μ * E) = A * μ * E := by ring
    linarith
  refine ⟨?_, ?_⟩
  · have h := section_7_price_corridor_noisy_variable_step_ergodic N τ μ hμ hsm g B
      α hα hαC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 obs hstep' S hS' n hn
    have e : A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 = (∑ k ∈ Finset.range n, α k) * μ *
        ∑ ip, ((∑ k ∈ Finset.range n, α k * xs (lam k) ip) / ∑ k ∈ Finset.range n, α k -
          xstar ip) ^ 2 := by rw [hAeq, hxeq]
    exact key _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (e ▸ h)
  · have h := section_7_price_corridor_noisy_variable_step_summable N τ μ hμ hsm g B
      α hα hαC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 obs hstep' S hS' n
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range n)
      (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ⟨0, Finset.mem_range.2 hn⟩
    refine ⟨k, Finset.mem_range.1 hk, key _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_⟩
    have h2 : ∑ i ∈ Finset.range n, α i * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        ∑ i ∈ Finset.range n, α i * ∑ ip, (xs (lam i) ip - xstar ip) ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hα i).le
    rw [← Finset.sum_mul, ← hAeq] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hμ.le
    have e : A * μ * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 =
        μ * (A * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) := by ring
    rw [e]
    linarith
