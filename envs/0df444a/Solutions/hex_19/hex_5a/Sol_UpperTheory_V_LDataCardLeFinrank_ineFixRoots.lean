-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.ineFixRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:40:03.53523+00:00
-- url     : https://prove2.me/submissions/e42133ef-a0cb-4993-90f7-42a5cc1741d8

import Mathlib
import Definitions.hex_2a.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelInertiaLeLevelDec
import Definitions.hex_40.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_IneFixRoots
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_48.hex_26.Thm_ReciprocityTheory_Gal_mem_Ine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 → ∀ (m : ℕ), m.Coprime l → ∀ ζ : Ω, ζ ^ m = 1 →
      (∀ ξ : Ω, ξ ^ m = 1 → A.valuation (ξ - ζ) < 1 → ξ = ζ) ∧ ∀ g ∈ Ine (F := F) A, g ζ = ζ := by
  intro F Ω _ _ _ _ _ l _ A hl m hm ζ hζ
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.coprime_zero_left _ |>.mp hm)
  have hv1 : ∀ x : Ω, x ^ m = 1 → A.valuation x = 1 := by
    intro x hx
    have h := congrArg A.valuation hx
    rw [map_pow, map_one] at h
    rcases lt_trichotomy (A.valuation x) 1 with h1 | h1 | h1
    · exact absurd h (pow_lt_one₀ zero_le' h1 hm0).ne
    · exact h1
    · exact absurd h (one_lt_pow₀ h1 hm0).ne'
  have hint : ∀ a : ℤ, A.valuation (a : Ω) ≤ 1 := fun a => by
    simpa using A.valuation_le_one (a : A)
  have hmv : ¬ A.valuation (m : Ω) < 1 := by
    intro hlt
    have hg : ((Nat.gcd m l : ℕ) : ℤ) = m * Nat.gcdA m l + l * Nat.gcdB m l := Nat.gcd_eq_gcd_ab m l
    rw [Nat.Coprime.gcd_eq_one hm] at hg
    have hΩ := congrArg (Int.cast : ℤ → Ω) hg
    push_cast at hΩ
    have h1 : A.valuation (1 : Ω) < 1 := by
      rw [hΩ]
      apply Valuation.map_add_lt
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hlt
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hl
    simp at h1
  have part1 : ∀ ξ : Ω, ξ ^ m = 1 → A.valuation (ξ - ζ) < 1 → ξ = ζ := by
    intro ξ hξ hlt
    by_contra hne
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      simp [zero_pow hm0] at hζ
    set η := ξ / ζ with hηdef
    have hη : η ^ m = 1 := by rw [hηdef, div_pow, hξ, hζ, div_one]
    have hη1 : η ≠ 1 := fun h => hne ((div_eq_one_iff_eq hζ0).mp h)
    have hvη : A.valuation (η - 1) < 1 := by
      have e : η - 1 = (ξ - ζ) / ζ := by rw [hηdef, sub_div, div_self hζ0]
      rw [e, map_div₀, hv1 ζ hζ, div_one]
      exact hlt
    have hpow1 : ∀ j, A.valuation (η ^ j) = 1 := fun j => by rw [map_pow, hv1 η hη, one_pow]
    have hterm : ∀ i, A.valuation (1 - η ^ i) < 1 := by
      intro i
      have e : 1 - η ^ i = -((∑ j ∈ Finset.range i, η ^ j) * (η - 1)) := by
        rw [geom_sum_mul]
        ring
      rw [e, Valuation.map_neg, map_mul]
      have hs : A.valuation (∑ j ∈ Finset.range i, η ^ j) ≤ 1 :=
        A.valuation.map_sum_le (fun j _ => (hpow1 j).le)
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hs) hvη
    have hsum0 : ∑ i ∈ Finset.range m, η ^ i = 0 := by
      rw [geom_sum_eq hη1, hη, sub_self, zero_div]
    have hmΩ : (m : Ω) = ∑ i ∈ Finset.range m, (1 - η ^ i) := by
      rw [Finset.sum_sub_distrib, hsum0, sub_zero]
      simp
    apply hmv
    rw [hmΩ]
    exact A.valuation.map_sum_lt one_ne_zero (fun i _ => hterm i)
  refine ⟨part1, ?_⟩
  intro g hg
  have hg2 := (mem_Ine.mp hg).2
  apply part1
  · rw [← map_pow, hζ, map_one]
  · exact hg2 ζ (hv1 ζ hζ).le
end UpperTheory.V.LDataCardLeFinrank
