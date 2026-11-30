-- Prove2me | Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
-- name    : V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:10:19.073973+00:00
-- url     : https://prove2.me/theorems/d708e10a-bcde-402a-87a1-3a174210ab5c
-- title:
--   Physical Scaling
-- statement:
--   Definitions and structural lemmas for Physical Scaling, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalScaling.lean

import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5F
noncomputable def physicalForward (x0 : Point d) (R rT : ℝ) (z : Point d) : Point d :=
  x0 + (R / rT) • z
noncomputable def physicalBackward (x0 : Point d) (R rT : ℝ) (x : Point d) : Point d :=
  (rT / R) • (x - x0)
noncomputable def physicalOracle (x0 : Point d) (L R rT : ℝ)
    (bar : PairOracle d) : PairOracle d :=
  { value := fun x => (L * R ^ (2 : ℕ) / rT ^ (2 : ℕ)) *
      bar.value (physicalBackward x0 R rT x)
    gradient := fun x => (L * R / rT) •
      bar.gradient (physicalBackward x0 R rT x) }
noncomputable def physicalObservation (x0 : Point d) (L R rT : ℝ)
    (obs : Observation d) : Observation d :=
  { point := physicalForward x0 R rT obs.point
    value := (L * R ^ (2 : ℕ) / rT ^ (2 : ℕ)) * obs.value
    gradient := (L * R / rT) • obs.gradient }
noncomputable def normalizedAdversaryAlgorithm (x0 : Point d) (L R rT : ℝ)
    (algorithm : DeterministicExactPairAlgorithm d) :
    DeterministicExactPairAlgorithm d :=
  { nextQuery := fun _ trace =>
      physicalBackward x0 R rT
        (algorithm.nextQuery x0 (trace.map (physicalObservation x0 L R rT)))
    output := fun _ trace =>
      physicalBackward x0 R rT
        (algorithm.output x0 (trace.map (physicalObservation x0 L R rT))) }
noncomputable def physicalTrace (x0 : Point d) (L R rT : ℝ)
    (trace : List (Observation d)) : List (Observation d) :=
  trace.map (physicalObservation x0 L R rT)
end V7.Stage5AboveTwoLowerS5F


