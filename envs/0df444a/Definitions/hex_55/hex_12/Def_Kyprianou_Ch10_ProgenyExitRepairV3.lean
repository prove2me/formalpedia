-- Prove2me | Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
-- name    : Kyprianou_Ch10_ProgenyExitRepairV3
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-06T11:39:16.782211+00:00
-- url     : https://prove2.me/theorems/55123b83-51f5-5589-b380-ae2bcde8d628
-- title:
--   Absorbed population paths and operational lower progeny exit
-- statement:
--   Integrate the population only from physical time zero, use the continuous scale representative and the actual absorbed càdlàg Markov branching path, and retain the operational lower exit when both physical exit times are infinite.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.7.

import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD
  (IsScaleFunction MechanismGrows scaleZ upcross extinction)

/-- Accumulated population on the nonnegative real time axis. -/
noncomputable def Kyprianou.Ch10.Bridges.stoppedProgenyV3
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (stop : Mass) : Mass :=
  if stop = ⊤ then Progeny.total Y.process w
  else ∫⁻ s in Ico (0 : ℝ) stop.toReal, Y.process (Real.toNNReal s) w ∂(volume : Measure ℝ)

/-- Discount accumulated nonnegative-time progeny, with the source's limit at q=0. -/
noncomputable def Kyprianou.Ch10.Bridges.discountedProgenyV3
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (q : Time) (w : Ω) (stop : Mass) : Mass :=
  Kyprianou.Ch10.StageD.extendedProgenyLaplace q
    (Kyprianou.Ch10.Bridges.stoppedProgenyV3 Y w stop)

/-- The lower exit in the progeny clock. The weak comparison retains
the case in which both physical times are infinite but the lower
operational exit occurs at finite total progeny. -/
def Kyprianou.Ch10.Bridges.LowerProgenyExitV3
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (a : Time) : Set Ω :=
  {ω | extinction Y ω ≤ upcross Y a ω ∧
    Kyprianou.Ch10.Bridges.stoppedProgenyV3 Y ω (extinction Y ω) < ⊤}

/-- Theorem 10.7 with genuine path assumptions, the continuous scale
representative, and the lower event stated in the progeny clock. -/
def Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) : Prop :=
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
  HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
  ∀ (x a q : Time), 0 < x → x ≤ a →
    ∀ (W : Time → ℝ), Continuous W → IsScaleFunction T q W → 0 < W a →
      ((∫⁻ ω in {ω | upcross Y a ω < extinction Y ω},
         Kyprianou.Ch10.Bridges.discountedProgenyV3 Y q ω (upcross Y a ω) ∂ Y.law x).toReal =
          scaleZ q W (a - x) -
            W (a - x) * scaleZ q W a / W a) ∧
      ((∫⁻ ω in Kyprianou.Ch10.Bridges.LowerProgenyExitV3 Y a,
         Kyprianou.Ch10.Bridges.discountedProgenyV3 Y q ω (extinction Y ω) ∂ Y.law x).toReal =
          W (a - x) / W a)


