-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_budget_certificate_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:08:28.229916+00:00
-- url     : https://prove2.me/submissions/dc4788c4-a7ae-4224-adf6-b62ee2282e89

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a0.hex_04.Thm_CarbonPricingTraffic_section_7_robust_misspecified_model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g ghat : J → N.Path → ℝ) (price : J → ℝ) (hprice : ∀ j, 0 ≤ price j)
    (ε : ℝ) (η δ B : J → ℝ)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hη : ∀ j ip, |ghat j ip - g j ip| ≤ η j)
    (hslack : ∀ j, η j * ∑ i, N.d i ≤ δ j)
    (hmargin : ∀ j, (Fintype.card N.Path : ℝ) * (ε + ∑ k, price k * η k) ^ 2 *
      ∑ ip, g j ip ^ 2 ≤ μ ^ 2 * (δ j - η j * ∑ i, N.d i) ^ 2)
    (x : N.Flow) (hx : x ∈ N.WE τhat (Inst.constExt ghat) price)
    (hxB : ∀ j, Inst.totalExt (Inst.constExt ghat) j x ≤ B j - δ j) :
    ∀ y ∈ N.WE τ (Inst.constExt g) price, N.Respects (Inst.constExt g) B y := by
  intro y hy j
  -- aggregate the priced factors into a single class with unit price
  have hred : ∀ (t : N.Flow → N.Flow) (h : J → N.Path → ℝ),
      N.WE t (Inst.constExt h) price = N.WE1 t (fun ip => ∑ k, price k * h k ip) 1 := by
    intro t h
    have hc : Inst.pricedCost t (Inst.constExt h) price =
        Inst.pricedCost t (N.single (fun ip => ∑ k, price k * h k ip)) (fun _ => (1:ℝ)) := by
      funext z ip
      simp [Inst.pricedCost, Inst.constExt, Inst.single]
    unfold Inst.WE1 Inst.WE
    rw [hc]
  have hx1 := hx; rw [hred] at hx1
  have hy1 := hy; rw [hred] at hy1
  obtain ⟨hxy, -⟩ := section_7_robust_misspecified_model N τ τhat μ hμ hsm
    (fun ip => ∑ k, price k * g k ip) (fun ip => ∑ k, price k * ghat k ip) 1 x y hx1 hy1
  set D := ∑ i, N.d i
  set c := ε + ∑ k, price k * η k
  have he : ∑ ip, (τhat x ip - τ x ip +
      1 * ((∑ k, price k * ghat k ip) - ∑ k, price k * g k ip)) ^ 2 ≤
      (Fintype.card N.Path : ℝ) * c ^ 2 := by
    have : ∀ ip ∈ Finset.univ, (τhat x ip - τ x ip +
        1 * ((∑ k, price k * ghat k ip) - ∑ k, price k * g k ip)) ^ 2 ≤ c ^ 2 := by
      intro ip _
      have h1 := hε x hx.1 ip
      have h2 : |1 * ((∑ k, price k * ghat k ip) - ∑ k, price k * g k ip)| ≤
          ∑ k, price k * η k := by
        rw [one_mul, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hprice k)]
        exact mul_le_mul_of_nonneg_left (hη k ip) (hprice k)
      have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
      calc _ = |τhat x ip - τ x ip +
              1 * ((∑ k, price k * ghat k ip) - ∑ k, price k * g k ip)| ^ 2 := (sq_abs _).symm
        _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have := Finset.sum_le_sum this
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  -- Cauchy–Schwarz for pollutant j
  have hG : Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j y =
      ∑ ip, g j ip * (x ip - y ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (g j) (fun ip => x ip - y ip)
  have hg2 : 0 ≤ ∑ ip, g j ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have h1 : μ ^ 2 * (Inst.totalExt (Inst.constExt g) j x -
      Inst.totalExt (Inst.constExt g) j y) ^ 2 ≤ μ ^ 2 * (δ j - η j * D) ^ 2 := by
    rw [hG]
    calc μ ^ 2 * (∑ ip, g j ip * (x ip - y ip)) ^ 2
        ≤ μ ^ 2 * ((∑ ip, g j ip ^ 2) * ∑ ip, (x ip - y ip) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (∑ ip, g j ip ^ 2) * (μ ^ 2 * ∑ ip, (x ip - y ip) ^ 2) := by ring
      _ ≤ (∑ ip, g j ip ^ 2) * ((Fintype.card N.Path : ℝ) * c ^ 2) :=
          mul_le_mul_of_nonneg_left (hxy.trans he) hg2
      _ = (Fintype.card N.Path : ℝ) * c ^ 2 * ∑ ip, g j ip ^ 2 := by ring
      _ ≤ _ := hmargin j
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  have h3 := abs_le_of_sq_le_sq h2 (by linarith [hslack j])
  have h4 := (abs_le.mp h3).1
  have hxs : ∑ ip, x ip = D := by
    rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hx.1.2 i
  have h5 : Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt ghat) j x ≤
      η j * D := by
    simp only [Inst.totalExt, Inst.constExt]
    rw [← Finset.sum_sub_distrib, ← hxs, Finset.mul_sum]
    refine Finset.sum_le_sum fun ip _ => ?_
    have hx0 := hx.1.1 ip
    have hh := hη j ip
    rw [abs_sub_comm] at hh
    have : g j ip - ghat j ip ≤ η j := le_trans (le_abs_self _) hh
    nlinarith
  linarith [hxB j]
