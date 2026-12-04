-- Prove2me | Definitions.hex_a8.hex_f0.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafIPOfTwoConstants
-- name    : Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafIPOfTwoConstants
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:19:14.452513+00:00
-- url     : https://prove2.me/theorems/a8f0f0fc-1197-590e-af26-9676e0d50566
-- title:
--   Leaf IPOf Two Constants
-- statement:
--   Definitions and structural lemmas for Leaf IPOf Two Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/LeafIPOfTwoConstants.lean

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN
noncomputable section
namespace GlobalTheory.InfinitePlacesProbe
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def ClauseA (O : FunData K Df) (C b : ℝ) : Prop :=
  ∀ vb : Matrix (Fin O.n) (Fin (Df.dQ Bs.μ0)) K, vb * Df.Pq Bs.μ0 = O.vmu Bs.μ0 →
    htMap (Pi.basisFun K (Fin (Df.dQ Bs.μ0))) (Df.XQ Bs.μ0) (Pi.basisFun K (Fin O.n)) O.X'
      (Matrix.mulVecLin vb) ≤ O.bIPa C b
def ClauseB (S : IndefData Df) (O : FunData K Df) (C b : ℝ) : Prop :=
  ∃ g : InfinitePlace K → ℝ, (∀ v p, Df.Qp Bs.μ0 p ≠ ⊥ → g v ≤ ∑ j, Real.log (S.lam j Bs.μ0 p v)) ∧
    -(3 * C * O.f * O.m * (O.N : ℝ) ^ 2 * Real.log b) ≤ meanInf K g
def scaleTest (O : FunData K Df) (t : InfinitePlace K → ℝ) : FunData K Df := { O with X' := scaleFrame t O.X' }
end GlobalTheory.InfinitePlacesProbe


