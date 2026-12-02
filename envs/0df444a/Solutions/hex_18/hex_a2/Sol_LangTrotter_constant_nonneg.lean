-- Prove2me | solution 1 for LangTrotter.constant_nonneg
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-01T21:18:09.076662+00:00
-- url     : https://prove2.me/submissions/933027f2-b01e-4647-95e1-33d885f9864a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d7.hex_cf.Def_LangTrotter
import Theorems.hex_07.hex_e7.Thm_LangTrotter_local_densities_exist_shared
import Theorems.hex_f7.hex_e3.Thm_LangTrotter_constant_sequence_converges_shared

open LangTrotter Filter

namespace LangTrotter

/-- A sequence that converges to `L` has `realLimit` equal to `L`. -/
lemma realLimit_eq_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto f atTop (nhds L)) : realLimit f = L := by
  unfold realLimit
  have hset : {L' : ℝ | Tendsto f atTop (nhds L')} = {L} := by
    ext L'
    constructor
    · intro hL'
      exact tendsto_nhds_unique hL' h
    · intro hL'
      rw [Set.mem_singleton_iff] at hL'
      subst hL'
      exact h
  rw [hset, csSup_singleton]

/-- A pointwise nonnegative sequence has a nonnegative limit. -/
lemma nonneg_of_tendsto_of_nonneg {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto f atTop (nhds L)) (hf : ∀ n, 0 ≤ f n) : 0 ≤ L :=
  le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall hf)

/-- The congruence density is nonnegative. -/
lemma residueDensity_nonneg (A B a : ℤ) (hΔ : discriminant A B ≠ 0)
    (m : ℕ) (hm : 0 < m) : 0 ≤ residueDensity A B a m := by
  have hlim := local_densities_exist_shared A B a hΔ m hm
  unfold residueDensity
  rw [realLimit_eq_of_tendsto hlim]
  exact nonneg_of_tendsto_of_nonneg hlim
    (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The constant-defining sequence is nonnegative. -/
lemma densitySequence_nonneg (A B a : ℤ) (hΔ : discriminant A B ≠ 0) (n : ℕ) :
    0 ≤ densitySequence A B a n := by
  unfold densitySequence
  exact mul_nonneg (Nat.cast_nonneg _)
    (residueDensity_nonneg A B a hΔ (Nat.factorial n) (Nat.factorial_pos n))

/-- The Lang–Trotter constant is nonnegative. -/
lemma langTrotterConstant_nonneg (A B a : ℤ) (hΔ : discriminant A B ≠ 0)
    (hNC : NonCM A B) : 0 ≤ langTrotterConstant A B a := by
  have hlim := constant_sequence_converges_shared A B a hΔ hNC
  have hL : 0 ≤ realLimit (densitySequence A B a) := by
    rw [realLimit_eq_of_tendsto hlim]
    exact nonneg_of_tendsto_of_nonneg hlim (densitySequence_nonneg A B a hΔ)
  have hcoef : (0 : ℝ) ≤ 2 / Real.pi := by positivity
  unfold langTrotterConstant
  exact mul_nonneg hcoef hL

end LangTrotter

theorem solution (A B a : ℤ)
    (hΔ : discriminant A B ≠ 0) (hNC : NonCM A B) :
    0 ≤ langTrotterConstant A B a :=
  langTrotterConstant_nonneg A B a hΔ hNC
