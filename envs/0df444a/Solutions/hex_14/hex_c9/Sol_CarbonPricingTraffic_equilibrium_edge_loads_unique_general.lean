-- Prove2me | solution 1 for CarbonPricingTraffic.equilibrium_edge_loads_unique_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:38:03.190644+00:00
-- url     : https://prove2.me/submissions/9fe4692d-ee2b-49af-9190-c4a9ade21486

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
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ) (l : ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∀ x ∈ N.WE1 τ g0 l, ∀ y ∈ N.WE1 τ g0 l,
      (∀ e, load x e = load y e) ∧ N.G1 g0 x = N.G1 g0 y ∧
        ∑ ip, τ x ip * x ip = ∑ ip, τ y ip * y ip := by
  intro load τ g0 x hx y hy
  have hexch : ∀ (f : E → ℝ) (w : N.Flow),
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), f e) * w ip = ∑ e, f e * load w e := by
    intro f w
    simp only [Finset.sum_mul, Finset.sum_filter, load]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  have hpair : ∀ (z w : N.Flow),
      ∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => l) z ip * w ip =
        ∑ ip, τ z ip * w ip + l * N.G1 g0 w := by
    intro z w
    rw [pricedCost_pair, Fintype.sum_unique (fun j : Unit => l * ∑ ip, N.single g0 j z ip * w ip)]
    rfl
  have A1 := wardrop_vi _ x hx.1 hx.2 y hy.1
  have A2 := wardrop_vi _ y hy.1 hy.2 x hx.1
  rw [hpair, hpair] at A1 A2
  have hτw : ∀ z w : N.Flow, ∑ ip, τ z ip * w ip = ∑ e, t e (load z e) * load w e :=
    fun z w => hexch (fun e => t e (load z e)) w
  rw [hτw, hτw] at A1 A2
  have hsum : ∑ e, (t e (load x e) - t e (load y e)) * (load x e - load y e) ≤ 0 := by
    have : ∑ e, (t e (load x e) - t e (load y e)) * (load x e - load y e) =
        (∑ e, t e (load x e) * load x e - ∑ e, t e (load x e) * load y e) +
        (∑ e, t e (load y e) * load y e - ∑ e, t e (load y e) * load x e) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [this]; linarith
  have hnn : ∀ e, 0 ≤ (t e (load x e) - t e (load y e)) * (load x e - load y e) := by
    intro e
    rcases lt_trichotomy (load x e) (load y e) with h | h | h
    · have := hmono e h; nlinarith
    · rw [h]; ring_nf; exact le_rfl
    · have := hmono e h; nlinarith
  have hzero : ∀ e, (t e (load x e) - t e (load y e)) * (load x e - load y e) = 0 := fun e =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hnn e)).1
      (le_antisymm hsum (Finset.sum_nonneg fun e _ => hnn e)) e (Finset.mem_univ e)
  have hload : ∀ e, load x e = load y e := by
    intro e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono e h
      have hpos : 0 < (t e (load x e) - t e (load y e)) * (load x e - load y e) := by nlinarith
      linarith [hzero e]
    · have := hmono e h
      have hpos : 0 < (t e (load x e) - t e (load y e)) * (load x e - load y e) := by nlinarith
      linarith [hzero e]
  refine ⟨hload, ?_, ?_⟩
  · show ∑ ip, g0 ip * x ip = ∑ ip, g0 ip * y ip
    rw [hexch ge x, hexch ge y]
    simp only [hload]
  · rw [hτw, hτw]
    simp only [hload]
