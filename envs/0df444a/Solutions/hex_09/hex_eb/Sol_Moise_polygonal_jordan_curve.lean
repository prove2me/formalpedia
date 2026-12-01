-- Prove2me | solution 1 for Moise.polygonal_jordan_curve
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:57:31.155433+00:00
-- url     : https://prove2.me/submissions/d884ab1d-c2ac-4ace-bcb1-b7fdc62badbe

import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Theorems.hex_d3.hex_ac.Thm_JordanCurve_jordan_curve_theorem

open Moise

theorem solution (P : EuclideanComplex 2)
    (_hfin : P.IsFinite) (_hdim : ∀ σ ∈ P.simplices, σ.dim ≤ 1)
    (hS1 : Nonempty (P.polyhedron ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ inside outside : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen inside ∧ IsOpen outside ∧
      IsConnected inside ∧ IsConnected outside ∧
      Bornology.IsBounded inside ∧ ¬ Bornology.IsBounded outside ∧
      Disjoint inside outside ∧
      inside ∪ outside = P.polyhedronᶜ ∧
      frontier inside = P.polyhedron ∧
      frontier outside = P.polyhedron := by
  obtain ⟨e⟩ := hS1
  let γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) :=
    Subtype.val ∘ e.symm
  have hγ : Continuous γ := continuous_subtype_val.comp e.symm.continuous
  have hi : Function.Injective γ := Subtype.val_injective.comp e.symm.injective
  have hr : Set.range γ = P.polyhedron := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e.symm z).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  simpa only [hr] using JordanCurve.jordan_curve_theorem γ hγ hi
