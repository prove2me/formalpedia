-- Prove2me | Definitions.hex_4b.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitaryStabilizerLiftsToSmallerSpace
-- name    : Development_AutomorphicArithmetic_DivisorFrames_UnitaryStabilizerLiftsToSmallerSpace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:34:14.913836+00:00
-- url     : https://prove2.me/theorems/4bbeb5bc-c881-59c6-84cb-65dc7bb2ec71
-- title:
--   Unitary Stabilizer Lifts To Smaller Space
-- statement:
--   Definitions and structural lemmas for Unitary Stabilizer Lifts To Smaller Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitaryStabilizerLiftsToSmallerSpace.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny
section SlopeTestRemainingChoices
variable {R : Type} [CommRing R] (c : R →+* R)
def sqf {n : ℕ} (J : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) : R := a ⬝ᵥ J *ᵥ fun i => c (b i)
end SlopeTestRemainingChoices


