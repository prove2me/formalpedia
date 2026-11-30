-- Prove2me | Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLieEUnitaryGroupIffOfInvolutive
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLieEUnitaryGroupIffOfInvolutive
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:02.58108+00:00
-- url     : https://prove2.me/theorems/4172850b-2fd8-46e0-8436-746389292d06
-- title:
--   Mem Lie EUnitary Group Iff Of Involutive
-- statement:
--   Definitions and structural lemmas for Mem Lie EUnitary Group Iff Of Involutive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemLieEUnitaryGroupIffOfInvolutive.lean

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace GlobalTheory.TubeLie
end GlobalTheory.TubeLie


