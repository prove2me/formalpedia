-- Prove2me | Definitions.hex_16.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HolomorphicExtensionCompactRep
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HolomorphicExtensionCompactRep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:01:24.686062+00:00
-- url     : https://prove2.me/theorems/16ccfbe5-f567-499b-b00a-7cd79a6399d2
-- title:
--   Holomorphic Extension Compact Rep
-- statement:
--   Definitions and structural lemmas for Holomorphic Extension Compact Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HolomorphicExtensionCompactRep.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IntegralAgainstLinearApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
open MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.HolExt
def peak {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : ℝ := 1 + 2 * n + 2 * g.trace.re
def intCLM {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K]
    (μ : Measure K) [IsFiniteMeasure μ] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p : K → B) (hp : Continuous p) : C(K, ℂ) →L[ℂ] B := GlobalTheory.IntegralAgainstMeasure.integralAgainst μ ⟨p, hp⟩
end GlobalTheory.HolExt


