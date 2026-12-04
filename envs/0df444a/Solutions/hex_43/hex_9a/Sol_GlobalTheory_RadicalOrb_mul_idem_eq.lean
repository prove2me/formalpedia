-- Prove2me | solution 1 for GlobalTheory.RadicalOrb.mul_idem_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:29.604402+00:00
-- url     : https://prove2.me/submissions/83c7fda7-143f-4297-b13a-c661df44bbad

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_24.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegralsStatement
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegrals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.RadicalOrb
variable {k : Type} [Field k] {r : ℕ}
namespace GlobalTheory.RadicalOrb
theorem _root_.solution {ε M : Matrix (Fin r) (Fin r) k} (hε : ε * ε = ε) (hM : ε * (M - 1) * (1 - ε) = M - 1) :
    M * ε = ε ∧ (1 - ε) * M = 1 - ε := by
  have h0 : (1 - ε) * ε = 0 := by rw [sub_mul, one_mul, hε, sub_self]
  have h1 : (M - 1) * ε = 0 := by
    rw [← hM, mul_assoc, h0, mul_zero]
  have h2 : (1 - ε) * (M - 1) = 0 := by
    rw [← hM, ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  constructor
  · have : M * ε = (M - 1) * ε + ε := by noncomm_ring
    rw [this, h1, zero_add]
  · have : (1 - ε) * M = (1 - ε) * (M - 1) + (1 - ε) := by noncomm_ring
    rw [this, h2, zero_add]
end GlobalTheory.RadicalOrb
