-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.levyMeshIncrementAndShiftLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:04:03.518505+00:00
-- url     : https://prove2.me/submissions/30a2fafc-27be-4800-84fd-b63132925228

import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_5b.hex_58.Thm_Kyprianou_Ch04_ito43_levy_nat_grid_independent
import Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h : NNReal) :
    let S (n : Nat) := X ((n:NNReal)*h)
    iIndepFun (fun i w => S (i+1) w-S i w) P ∧
    (∀ i, P.map (fun w => S (i+1) w-S i w) = P.map (X h)) ∧
    (∀ n, P.map (fun (w : Omega) (k : Nat) => S (n+k) w-S n w) =
      P.map (fun (w : Omega) (k : Nat) => S k w)) := by
  dsimp only
  let u (n : Nat) := (n:NNReal)*h
  have hu : Monotone u := by
    intro n m hnm
    dsimp [u]
    gcongr
  obtain ⟨Y,hY,hm,he⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  have hi := Kyprianou.Ch04.ito43_levy_nat_grid_independent P Y hY u hu
  have hAE (n : Nat) : (fun w => Y (u (n+1)) w-Y (u n) w) =ᵐ[P]
      (fun w => X (u (n+1)) w-X (u n) w) := by
    filter_upwards [he] with w hw
    rw [hw,hw]
  refine ⟨(iIndepFun_congr hAE).mp hi,?_,?_⟩
  · intro i
    simpa [Nat.cast_add,add_mul] using hX.2.2.1 ((i:NNReal)*h) h
  · intro n
    let G (f : NNReal→Real) (k : Nat) := f ((k:NNReal)*h)
    have hG : Measurable G := measurable_pi_lambda _ fun k => measurable_pi_apply _
    have hU : Measurable (fun (w : Omega) (t : NNReal) =>
        X ((n:NNReal)*h+t) w-X ((n:NNReal)*h) w) :=
      measurable_pi_lambda _ fun t => (hX.1 _).sub (hX.1 _)
    have hV : Measurable (fun (w : Omega) (t : NNReal) => X t w) :=
      measurable_pi_lambda _ hX.1
    have hL := congrArg (fun mu : Measure (NNReal→Real) => mu.map G)
      (Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw P X hX ((n:NNReal)*h))
    rw [Measure.map_map hG hU,Measure.map_map hG hV] at hL
    simpa [G,Function.comp_def,Nat.cast_add,add_mul] using hL
