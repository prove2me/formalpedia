-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_emission_gap_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:49:45.832151+00:00
-- url     : https://prove2.me/submissions/a37aa575-8617-41eb-a175-8db54302cbe5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic.Aux3

lemma lin_comb {κ : Type} [Fintype κ] (c u v : κ → ℝ) (a b : ℝ) :
    ∑ k, c k * (a * u k + b * v k) = a * ∑ k, c k * u k + b * ∑ k, c k * v k := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_update_mul {κ : Type} [Fintype κ] [DecidableEq κ] (f a : κ → ℝ) (j : κ) (v : ℝ) :
    ∑ k, Function.update f j v k * a k = ∑ k, f k * a k + (v - f j) * a j := by
  have : ∀ k, Function.update f j v k * a k = f k * a k + (if k = j then (v - f j) * a j else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pricedCost_pair {N : Inst} {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (price : J → ℝ) (x z : N.Flow) :
    ∑ ip, Inst.pricedCost τ g price x ip * z ip =
      ∑ ip, τ x ip * z ip + ∑ j, price j * ∑ ip, g j x ip * z ip := by
  simp only [Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.Aux3
namespace CarbonPricingTraffic.Aux4

open Inst

lemma wardrop_vi {N : Inst} (c x : N.Flow) (hx : x ∈ N.feasible)
    (hw : ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩)
    (z : N.Flow) (hz : z ∈ N.feasible) : ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip := by
  let μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
  have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
    Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
  have hμeq : ∀ ip : N.Path, c ip * x ip = μ ip.1 * x ip := by
    intro ⟨i, p⟩
    rcases (hx.1 ⟨i, p⟩).lt_or_eq with h | h
    · have h1 : c ⟨i, p⟩ ≤ μ i := Finset.le_inf' _ _ (fun q _ => hw i p q h)
      rw [le_antisymm h1 (hμle ⟨i, p⟩)]
    · rw [← h]; simp
  have hsum : ∀ w : N.Flow, w ∈ N.feasible → ∑ ip, μ ip.1 * w ip = ∑ i, μ i * N.d i := by
    intro w hw
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw.2 i, Finset.mul_sum]
  calc ∑ ip, c ip * x ip = ∑ ip, μ ip.1 * x ip := Finset.sum_congr rfl fun ip _ => hμeq ip
    _ = ∑ ip, μ ip.1 * z ip := by rw [hsum x hx, hsum z hz]
    _ ≤ ∑ ip, c ip * z ip :=
      Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hμle ip) (hz.1 ip)

lemma sum_sub_mul {κ : Type} [Fintype κ] (c u v : κ → ℝ) :
    ∑ k, c k * (u k - v k) = ∑ k, c k * u k - ∑ k, c k * v k := by
  simp only [mul_sub, Finset.sum_sub_distrib]

end CarbonPricingTraffic.Aux4

open CarbonPricingTraffic CarbonPricingTraffic.Aux3 CarbonPricingTraffic.Aux4 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (y : N.Flow) (hy : y ∈ N.feasible) :
    (∀ (t : ℝ) (x : N.Flow), x ∈ N.WE1 τ g0 t →
      t * (N.G1 g0 x - N.G1 g0 y) ≤ ∑ ip, τ y ip * (y ip - x ip)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ N.G1 g0 y + C / t := by
  have hpair : ∀ (l : ℝ) (y z : N.Flow),
      ∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => l) y ip * z ip =
        ∑ ip, τ y ip * z ip + l * N.G1 g0 z := by
    intro l y z
    rw [pricedCost_pair, Fintype.sum_unique (fun j : Unit => l * ∑ ip, N.single g0 j y ip * z ip)]
    rfl
  have part1 : ∀ (t : ℝ) (x : N.Flow), x ∈ N.WE1 τ g0 t →
      t * (N.G1 g0 x - N.G1 g0 y) ≤ ∑ ip, τ y ip * (y ip - x ip) := by
    intro t x hx
    have A := wardrop_vi _ x hx.1 hx.2 y hy
    rw [hpair, hpair] at A
    have M := hmon x hx.1 y hy
    have e1 : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
        ∑ ip, τ x ip * x ip - ∑ ip, τ x ip * y ip - (∑ ip, τ y ip * x ip - ∑ ip, τ y ip * y ip) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e1] at M
    rw [sum_sub_mul]
    nlinarith
  refine ⟨part1, ∑ ip, |τ y ip| * (y ip + N.d ip.1),
    Finset.sum_nonneg fun ip _ => mul_nonneg (abs_nonneg _) (add_nonneg (hy.1 ip) (N.d_pos _).le), ?_⟩
  intro t ht x hx
  have hxle : ∀ ip, x ip ≤ N.d ip.1 := by
    rintro ⟨i, p⟩
    rw [← hx.1.2 i]
    exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1.1 ⟨i, q⟩)
      (Finset.mem_univ p)
  have hb : ∑ ip, τ y ip * (y ip - x ip) ≤ ∑ ip, |τ y ip| * (y ip + N.d ip.1) := by
    refine Finset.sum_le_sum fun ip _ => ?_
    have h1 : |y ip - x ip| ≤ y ip + N.d ip.1 := by
      rw [abs_le]; constructor <;> linarith [hy.1 ip, hx.1.1 ip, hxle ip]
    calc τ y ip * (y ip - x ip) ≤ |τ y ip * (y ip - x ip)| := le_abs_self _
      _ = |τ y ip| * |y ip - x ip| := abs_mul _ _
      _ ≤ |τ y ip| * (y ip + N.d ip.1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h2 := part1 t x hx
  have h3 : N.G1 g0 x - N.G1 g0 y ≤ (∑ ip, |τ y ip| * (y ip + N.d ip.1)) / t := by
    rw [le_div_iff₀ ht]; linarith
  linarith
