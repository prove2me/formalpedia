-- Prove2me | Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDisc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDisc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:00.167393+00:00
-- url     : https://prove2.me/theorems/8f63d20f-737e-4e48-a7ae-7e537694f23f
-- title:
--   Log Singular Integrable Disc
-- statement:
--   Definitions and structural lemmas for Log Singular Integrable Disc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularIntegrableDisc.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
namespace GlobalTheory.PoincareDisc
open Real Set Filter Topology
open scoped ENNReal
end GlobalTheory.PoincareDisc


