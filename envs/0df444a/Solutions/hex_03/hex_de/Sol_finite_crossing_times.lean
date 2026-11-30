-- Prove2me | solution 1 for finite_crossing_times
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:03.729461+00:00
-- url     : https://prove2.me/submissions/352e1141-d645-4ea3-b292-2fd0d4ba381f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ce.hex_05.Thm_phase_cost
public import Theorems.hex_80.hex_9d.Thm_one_le_crossingMult

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U) {α : ℝ}
    (hα0 : 0 < α) (hα : α < 2 * Real.pi) :
    {t ∈ Ioo 0 b | ∃ x : E, x ≠ 0 ∧ U t x = exp (α * I) • x}.Finite := by
  by_contra hinf
  obtain ⟨hfin, -⟩ := phase_cost hU hα0 hα
  set c := crossingCount U α (Ioo 0 b) with hc
  lift c to ℕ using hfin.ne with N hN
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ ∑ t ∈ s, crossingMult U α t := by
    calc ((N + 1 : ℕ) : ℕ∞) = ∑ _t ∈ s, (1 : ℕ∞) := by simp [hcard]
      _ ≤ ∑ t ∈ s, crossingMult U α t := by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨-, x, hx, hUx⟩ := hs ht
        exact one_le_crossingMult hx hUx
  have hle2 : ∑ t ∈ s, crossingMult U α t ≤ crossingCount U α (Ioo 0 b) :=
    le_iSup₂_of_le s (fun t ht => (hs ht).1) le_rfl
  have := hle.trans hle2
  rw [← hc] at this
  norm_cast at this
  omega
