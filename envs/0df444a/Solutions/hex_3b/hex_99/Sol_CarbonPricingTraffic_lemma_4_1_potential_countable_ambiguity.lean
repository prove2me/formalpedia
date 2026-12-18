-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_potential_countable_ambiguity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:57:58.974431+00:00
-- url     : https://prove2.me/submissions/cc6497e6-b455-4be8-a8a7-400758c49418

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1
import Theorems.hex_7c.hex_7e.Thm_CarbonPricingTraffic_lemma_4_1_potential_monotone

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) :
    Set.Countable {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      ∃ y ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≠ Ψ y ∨ Φ x ≠ Φ y} := by
  set W := fun t : ℝ => N.WE τ (fun (_ : Unit) => g) (fun _ => t) with hW
  -- at a fixed price, `Φ + t Ψ` is constant on the equilibria
  have hconst : ∀ t, 0 ≤ t → ∀ x ∈ W t, ∀ y ∈ W t, Φ x + t * Ψ x = Φ y + t * Ψ y := by
    intro t ht x hx y hy
    have hiff := fun z hz => (proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht)).1 z hz
    have h1 := (hiff x hx.1).1 hx y hy.1
    have h2 := (hiff y hy.1).1 hy x hx.1
    linarith
  set S := {t : ℝ | 0 ≤ t ∧ ∃ x ∈ W t, ∃ y ∈ W t, Ψ x ≠ Ψ y ∨ Φ x ≠ Φ y}
  have hΨne : ∀ t ∈ S, ∃ x ∈ W t, ∃ y ∈ W t, Ψ x ≠ Ψ y := by
    rintro t ⟨ht, x, hx, y, hy, h | h⟩
    · exact ⟨x, hx, y, hy, h⟩
    · refine ⟨x, hx, y, hy, fun he => h ?_⟩
      have := hconst t ht x hx y hy
      rw [he] at this; linarith
  have key : ∀ t ∈ S, ∃ q : ℚ, (∃ x ∈ W t, (q : ℝ) < Ψ x) ∧ (∃ y ∈ W t, Ψ y < q) := by
    intro t htS
    obtain ⟨x, hx, y, hy, hne⟩ := hΨne t htS
    rcases hne.lt_or_gt with hlt | hlt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, ⟨y, hy, hq2⟩, ⟨x, hx, hq1⟩⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, ⟨x, hx, hq2⟩, ⟨y, hy, hq1⟩⟩
  choose f hf using key
  have hdec : ∀ (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S), s < t → (f t ht : ℝ) < f s hs := by
    intro s t hs ht hst
    obtain ⟨-, ⟨ys, hys, hys'⟩⟩ := hf s hs
    obtain ⟨⟨xt, hxt, hxt'⟩, -⟩ := hf t ht
    have := (lemma_4_1_potential_monotone N τ Φ hΦ g Ψ hΨ s t hs.1 hst ys xt hys hxt).1
    linarith
  have hinj : Function.Injective fun p : S => f p.1 p.2 := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    simp only at hst
    by_contra hne
    have hne' : s ≠ t := fun h => hne (Subtype.ext h)
    rcases hne'.lt_or_gt with h | h
    · have := hdec s t hs ht h
      rw [hst] at this; exact lt_irrefl _ this
    · have := hdec t s ht hs h
      rw [hst] at this; exact lt_irrefl _ this
  exact Set.countable_coe_iff.1 hinj.countable
