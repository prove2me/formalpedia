-- Prove2me | Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2
-- name    : Kyprianou_Ch10_ProgenyExitRepairV2
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-06T09:55:25.655512+00:00
-- url     : https://prove2.me/theorems/45b5d7ff-1cf5-5de0-83f5-cd6b98be786a
-- title:
--   Absorbed population paths and operational lower progeny exit
-- statement:
--   For an absorbed càdlàg branching population with the stated mechanism and the continuous scale representative, both upper and lower exit transforms are given by the scale functions. The lower event includes finite operational progeny at the double-infinite physical boundary.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.7.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD
  (IsScaleFunction MechanismGrows scaleZ upcross extinction progenyUntil discountedUntil)

/-- An absorbed path stays at zero or at infinite mass once it reaches
either endpoint. This is a property of the actual population path. -/
def Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) : Prop :=
  ∀ x : Time, ∀ᵐ ω ∂Y.law x,
    ∀ s t : Time, s ≤ t →
      (Y.process s ω = 0 → Y.process t ω = 0) ∧
      (Y.process s ω = ⊤ → Y.process t ω = ⊤)

/-- The lower exit in the progeny clock. The weak comparison retains
the case in which both physical times are infinite but the lower
operational exit occurs at finite total progeny. -/
def Kyprianou.Ch10.Bridges.LowerProgenyExit
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (a : Time) : Set Ω :=
  {ω | extinction Y ω ≤ upcross Y a ω ∧
    progenyUntil Y ω (extinction Y ω) < ⊤}

/-- Theorem 10.7 with genuine path assumptions, the continuous scale
representative, and the lower event stated in the progeny clock. -/
def Kyprianou.Ch10.Bridges.progenyExitIdentitiesV2
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) : Prop :=
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
  HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
  ∀ (x a q : Time), 0 < x → x ≤ a →
    ∀ (W : Time → ℝ), Continuous W → IsScaleFunction T q W → 0 < W a →
      ((∫⁻ ω in {ω | upcross Y a ω < extinction Y ω},
         discountedUntil Y q ω (upcross Y a ω) ∂ Y.law x).toReal =
          scaleZ q W (a - x) -
            W (a - x) * scaleZ q W a / W a) ∧
      ((∫⁻ ω in Kyprianou.Ch10.Bridges.LowerProgenyExit Y a,
         discountedUntil Y q ω (extinction Y ω) ∂ Y.law x).toReal =
          W (a - x) / W a)


