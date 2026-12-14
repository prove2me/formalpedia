-- Prove2me | solution 1 for WitnessExpansion.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:27.217977+00:00
-- url     : https://prove2.me/submissions/24e9f75a-9ec0-4b2a-860c-a16204e89b8c

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory WitnessExpansion
open scoped ComplexOrder

theorem solution {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (O ρ : Matrix D D ℂ) (hρ : IsState ρ) :
    Continuous (fun U : G => wexp O (U : unitaryGroup D ℂ) ρ) ∧
    weNormInf O G ρ = ⨆ U : G, wexp O (U : unitaryGroup D ℂ) ρ := by
  have hf : Continuous (fun U : unitaryGroup D ℂ => wexp O U ρ) := by
    unfold wexp
    fun_prop
  refine ⟨hf.comp continuous_subtype_val, ?_⟩
  have hcl : G.topologicalClosure = G :=
    le_antisymm (G.topologicalClosure_minimal le_rfl hG) G.le_topologicalClosure
  have hc : Continuous (fun U : G.topologicalClosure => wexp O (U : unitaryGroup D ℂ) ρ) :=
    hf.comp continuous_subtype_val
  calc
    weNormInf O G ρ = ⨆ U : G.topologicalClosure, wexp O (U : unitaryGroup D ℂ) ρ := by
      rw [weNormInf, essSup_eq_sInf, ← csInf_upperBounds_range (isCompact_range hc).bddAbove]
      apply congrArg sInf
      ext a
      have ho : IsOpen {U : unitaryGroup D ℂ | a < wexp O U ρ} :=
        isOpen_lt continuous_const hf
      have hi : Continuous (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) :=
        continuous_subtype_val
      rw [Set.mem_ofPred_eq, haarProb, Measure.map_apply measurable_subtype_coe ho.measurableSet,
        (ho.preimage hi).measure_eq_zero_iff
          (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))]
      rw [Set.eq_empty_iff_forall_notMem]
      constructor
      · rintro h _ ⟨U, rfl⟩
        exact le_of_not_gt (h U)
      · intro h U
        exact not_lt_of_ge (h (Set.mem_range_self U))
    _ = ⨆ U : G, wexp O (U : unitaryGroup D ℂ) ρ := by rw [hcl]
