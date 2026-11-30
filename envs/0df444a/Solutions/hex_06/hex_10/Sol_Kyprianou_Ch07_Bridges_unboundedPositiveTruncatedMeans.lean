-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.unboundedPositiveTruncatedMeans
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:52:33.286314+00:00
-- url     : https://prove2.me/submissions/a0713183-08d1-4000-b013-702d08381c42


import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → Real) (hm : Measurable Z)
    (hInf : (∫⁻ w, ENNReal.ofReal (Z w) ∂P) = ⊤) :
    (∀ k : Nat, Integrable (fun w => min (max (Z w) 0) (k : Real)) P) ∧
    (∀ B : Real, ∃ k : Nat, B <
      ∫ w, min (max (Z w) 0) (k : Real) ∂P) := by
  let C (k : Nat) (w : Omega) := min (max (Z w) 0) (k : Real)
  have hmC (k : Nat) : Measurable (C k) := (hm.max measurable_const).min measurable_const
  have hnn (k : Nat) (w : Omega) : 0 ≤ C k w :=
    le_min (le_max_right _ _) (Nat.cast_nonneg _)
  have hi (k : Nat) : Integrable (C k) P := by
    apply (integrable_const (k : Real)).mono' (hmC k).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn k w)]
      exact min_le_right _ _
  refine ⟨hi, ?_⟩
  have hM : Monotone (fun k : Nat => fun w => ENNReal.ofReal (C k w)) := by
    intro k l hkl w
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hkl))
  have he (w : Omega) : (⨆ k : Nat, ENNReal.ofReal (C k w)) =
      ENNReal.ofReal (Z w) := by
    have hz : ENNReal.ofReal (max (Z w) 0) = ENNReal.ofReal (Z w) := by
      by_cases h : 0 ≤ Z w
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
    rw [← hz]
    apply le_antisymm
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨k,hk⟩ := exists_nat_ge (max (Z w) 0)
      exact le_iSup_of_le k (by simp [C,min_eq_left hk])
  have ht : (⨆ k : Nat, ∫⁻ w, ENNReal.ofReal (C k w) ∂P) = ⊤ := by
    rw [← lintegral_iSup (fun k => (hmC k).ennreal_ofReal) hM]
    simp_rw [he]
    exact hInf
  intro B
  by_contra! h
  have hle : (⨆ k : Nat, ∫⁻ w, ENNReal.ofReal (C k w) ∂P) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hnn k))]
    exact ENNReal.ofReal_le_ofReal (h k)
  rw [ht] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)
