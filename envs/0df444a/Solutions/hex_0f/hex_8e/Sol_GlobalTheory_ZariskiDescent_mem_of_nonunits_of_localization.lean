-- Prove2me | solution 1 for GlobalTheory.ZariskiDescent.mem_of_nonunits_of_localization
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:14:28.020935+00:00
-- url     : https://prove2.me/submissions/f6338bc5-57c9-4a2f-8ef4-50e7adf2f3a3

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Polynomial

theorem solution {L : Type} [Field L] (V : ValuationSubring L)
    [IsDiscreteValuationRing V] {A : Type} [CommRing A] (ι : A →+* L) (hι : Function.Injective ι)
    (hV : ∀ a, ι a ∈ V)
    (hloc : ∀ s ∈ V, ∃ b d : A, ι d ≠ 0 ∧ (ι d)⁻¹ ∈ V ∧ s = ι b / ι d)
    (P₁ : Ideal A) [P₁.IsPrime] (hne : P₁ ≠ ⊥) (hP₁ : ∀ z ∈ P₁, ι z ∈ V.nonunits) :
    ∀ x, ι x ∈ V.nonunits → x ∈ P₁ := by
  classical
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact P₁.zero_mem
  obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hιx0 : ι x ≠ 0 := fun h => hx0 (hι (by simpa using h))
  have hιz0 : ι z ≠ 0 := fun h => hz0 (hι (by simpa using h))
  -- elements of V
  let ax : V := ⟨ι x, hV x⟩
  let az : V := ⟨ι z, hV z⟩
  have hax0 : ax ≠ 0 := fun h => hιx0 (by simpa [ax] using congrArg Subtype.val h)
  have haz0 : az ≠ 0 := fun h => hιz0 (by simpa [az] using congrArg Subtype.val h)
  have haxnu : ¬ IsUnit ax := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have hinv : (ι x)⁻¹ ∈ V := by
      have h1 : ((u⁻¹ : Vˣ) : V) * ax = 1 := by rw [← hu']; simp
      have h2 := congrArg Subtype.val h1
      have e : (((u⁻¹ : Vˣ) : V) : L) = (ι x)⁻¹ := by
        have : (((u⁻¹ : Vˣ) : V) : L) * ι x = 1 := by simpa [ax] using h2
        exact eq_inv_of_mul_eq_one_left this
      rw [← e]
      exact (((u⁻¹ : Vˣ) : V)).2
    rcases ((ValuationSubring.mem_nonunits_iff_or V).1 hx) with h | h
    · exact hιx0 h
    · exact h hinv
  have hv1 : 1 ≤ IsDiscreteValuationRing.addVal V ax := by
    have hne0 : IsDiscreteValuationRing.addVal V ax ≠ 0 := fun h =>
      haxnu (IsDiscreteValuationRing.addVal_eq_zero_iff.1 h)
    exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hne0)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, IsDiscreteValuationRing.addVal V az = m := by
    have : IsDiscreteValuationRing.addVal V az ≠ ⊤ := fun h => haz0 (IsDiscreteValuationRing.addVal_eq_top_iff.1 h)
    exact ENat.ne_top_iff_exists.1 this |>.imp fun m hm => hm.symm
  have hdvd : az ∣ ax ^ m := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hm, IsDiscreteValuationRing.addVal_pow]
    calc (m : ℕ∞) = m • (1 : ℕ∞) := by simp
      _ ≤ m • IsDiscreteValuationRing.addVal V ax := nsmul_le_nsmul_right hv1 m
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨bb, d, hd0, hdinv, hcbd⟩ := hloc (c : L) c.2
  have hc' : ι x ^ m = ι z * (ι bb / ι d) := by
    have := congrArg Subtype.val hc
    simpa [ax, az, hcbd] using this
  have hmul : x ^ m * d = z * bb := by
    apply hι
    have : ι x ^ m * ι d = ι z * ι bb := by
      rw [hc']; field_simp
    simpa using this
  have hmem : x ^ m * d ∈ P₁ := by rw [hmul]; exact P₁.mul_mem_right _ hzP
  rcases (Ideal.IsPrime.mem_or_mem inferInstance hmem) with h | h
  · exact Ideal.IsPrime.mem_of_pow_mem inferInstance m h
  · exfalso
    have := (ValuationSubring.mem_nonunits_iff_or V).1 (hP₁ d h)
    rcases this with h0 | h0
    · exact hd0 h0
    · exact h0 hdinv
