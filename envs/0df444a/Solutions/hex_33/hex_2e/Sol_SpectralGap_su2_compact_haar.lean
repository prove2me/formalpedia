-- Prove2me | solution 1 for SpectralGap.su2_compact_haar
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:04:27.479903+00:00
-- url     : https://prove2.me/submissions/7490de4d-af32-4eb4-8ef0-b2def8ffeed7

import Mathlib
import Definitions.hex_ee.hex_64.Def_SpectralGap_Defs
open SpectralGap
open Filter MeasureTheory
noncomputable section
theorem solution :
    CompactSpace SU2 ∧ ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by
  have hcpt : IsCompact (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hcl : IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
      have : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
          {A | A * star A = 1} ∩ {A | A.det = 1} := by
        ext A
        simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      rw [this]
      exact (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const).inter
        (isClosed_eq (continuous_id.matrix_det) continuous_const)
    have hsub : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆
        Set.pi Set.univ (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 2 =>
          Metric.closedBall (0 : ℂ) 1)) := by
      intro A hA i _ j _
      have hU := (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
      simpa using entry_norm_bound_of_unitary hU i j
    have hK : IsCompact (Set.pi Set.univ (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 2 =>
          Metric.closedBall (0 : ℂ) 1)) : Set (Fin 2 → Fin 2 → ℂ)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    exact hK.of_isClosed_subset hcl hsub
  haveI hC : CompactSpace SU2 := isCompact_iff_compactSpace.mp hcpt
  haveI : ContinuousInv SU2 :=
    ⟨continuous_induced_rng.2 (continuous_star.comp continuous_subtype_val)⟩
  haveI : IsTopologicalGroup SU2 := {}
  haveI : BorelSpace SU2 := ⟨rfl⟩
  refine ⟨hC, Measure.haarMeasure ⊤, inferInstance, ⟨?_⟩⟩
  simpa using Measure.haarMeasure_self (G := SU2) (K₀ := ⊤)
end

