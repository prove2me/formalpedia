-- Prove2me | Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:21:41.395262+00:00
-- url     : https://prove2.me/theorems/4e64f12d-dbef-52da-a747-717a67c538e6
-- title:
--   Norm Tau Emb Pos Pl Conj Eq
-- statement:
--   Definitions and structural lemmas for Norm Tau Emb Pos Pl Conj Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormTauEmbPosPlConjEq.lean

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
namespace GlobalTheory.KerStd
open GlobalTheory.InertCompare GlobalTheory.Proof.IdempotentLatticeSequence
section General
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
end General
end GlobalTheory.KerStd


