-- Prove2me | Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:47.00165+00:00
-- url     : https://prove2.me/theorems/ed88b8e0-0293-4063-90c2-5c7fd0c78874
-- title:
--   Norm Le Of Distinct
-- statement:
--   Definitions and structural lemmas for Norm Le Of Distinct, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormLeOfDistinct.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
namespace GlobalTheory.MomOne.Triang
variable {q : ℕ} [Fact q.Prime]
end GlobalTheory.MomOne.Triang


