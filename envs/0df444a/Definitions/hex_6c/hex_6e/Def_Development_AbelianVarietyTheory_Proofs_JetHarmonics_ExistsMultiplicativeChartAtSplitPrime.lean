-- Prove2me | Definitions.hex_6c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMultiplicativeChartAtSplitPrime
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMultiplicativeChartAtSplitPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:33:51.296229+00:00
-- url     : https://prove2.me/theorems/6c6ec941-9cd7-4016-af09-f394eb82a08e
-- title:
--   Exists Multiplicative Chart At Split Prime
-- statement:
--   Definitions and structural lemmas for Exists Multiplicative Chart At Split Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMultiplicativeChartAtSplitPrime.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Definitions.hex_d9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeightOneOfSplit
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_8b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsIsoGmOfMap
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
namespace GlobalTheory.MomOne.SplitChart
open ChordLaw
section Algebra
variable {k : Type} [CommRing k] {σ : Type}
end Algebra
end GlobalTheory.MomOne.SplitChart


