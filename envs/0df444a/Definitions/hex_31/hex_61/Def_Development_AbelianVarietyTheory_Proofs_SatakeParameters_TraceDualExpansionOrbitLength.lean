-- Prove2me | Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLength
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLength
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:41:39.844531+00:00
-- url     : https://prove2.me/theorems/3161ddef-b34f-5fb0-8de4-73edad51bf9e
-- title:
--   Trace Dual Expansion Orbit Length
-- statement:
--   Definitions and structural lemmas for Trace Dual Expansion Orbit Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceDualExpansionOrbitLength.lean

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
namespace GlobalTheory.TrDualExpand
variable {K : Type} [Field K]
end GlobalTheory.TrDualExpand
namespace GlobalTheory.KerStd.HypCoord
end GlobalTheory.KerStd.HypCoord


