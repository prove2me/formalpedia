-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.stationaryMaximalUnitIncrementLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:19:34.180142+00:00
-- url     : https://prove2.me/submissions/dcd56b99-de7a-403d-936a-4a776cb4c79f

import Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch07_Bridges_unitBlockDenseCoordinateRepresentation
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_66.hex_84.Def_Kyprianou_Ch07_UnitTimeOscillationObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    (∀ n : Nat, AEMeasurable (Kyprianou.Ch07.maximalUnitIncrement X n) P) ∧
    (∀ n : Nat, P.map (Kyprianou.Ch07.maximalUnitIncrement X n) =
      P.map (Kyprianou.Ch07.maximalUnitIncrement X 0)) := by
  let samples : Nat → NNReal
    | 0 => 0
    | 1 => 1
    | i+2 => TopologicalSpace.denseSeq NNReal i
  have hd0 : Dense (range (TopologicalSpace.denseSeq NNReal)) :=
    TopologicalSpace.denseRange_denseSeq NNReal
  have hd : Dense (range samples) := by
    apply hd0.mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i+2, rfl⟩
  have h0 : (0 : NNReal) ∈ range samples := ⟨0, rfl⟩
  have h1 : (1 : NNReal) ∈ range samples := ⟨1, rfl⟩
  let G : (NNReal → Real) → Real := fun f =>
    (⨆ i : Nat, if samples i ≤ 1 then ENNReal.ofReal |f (samples i)| else 0).toReal
  have hG : Measurable G := by
    unfold G
    apply Measurable.ennreal_toReal
    apply Measurable.iSup
    intro i
    by_cases h : samples i ≤ 1
    · simp only [if_pos h]
      exact (measurable_pi_apply (samples i)).abs.ennreal_ofReal
    · simp only [if_neg h]
      exact measurable_const
  let V (n : Nat) (w : Omega) (t : NNReal) := X ((n : NNReal) + t) w - X n w
  have hV (n : Nat) : Measurable (V n) :=
    measurable_pi_lambda _ (fun t => (hX.1 ((n : NNReal)+t)).sub (hX.1 n))
  have he (n : Nat) : Kyprianou.Ch07.maximalUnitIncrement X n =ᵐ[P] G ∘ V n :=
    Kyprianou.Ch07.Bridges.unitBlockDenseCoordinateRepresentation
      P X hX samples hd h0 h1 n
  have hl (n : Nat) : P.map (Kyprianou.Ch07.maximalUnitIncrement X n) =
      (P.map (fun w t => X t w)).map G := by
    rw [Measure.map_congr (he n), ← Measure.map_map hG (hV n)]
    have h := Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw P X hX (n : NNReal)
    rw [show P.map (V n) = P.map (fun w t => X t w) from h]
  exact ⟨fun n => (hG.comp (hV n)).aemeasurable.congr (he n).symm,
    fun n => (hl n).trans (hl 0).symm⟩
