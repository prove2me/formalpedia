-- Prove2me | Definitions.hex_8a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLocalQuotientMassEqMeasureRatio
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLocalQuotientMassEqMeasureRatio
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:29:14.736538+00:00
-- url     : https://prove2.me/theorems/8acffda6-ef6f-56b6-adc8-1d3c25d02a89
-- title:
--   Prod Local Quotient Mass Eq Measure Ratio
-- statement:
--   Definitions and structural lemmas for Prod Local Quotient Mass Eq Measure Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLocalQuotientMassEqMeasureRatio.lean

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Definitions.hex_72.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_WeilQuotientGlobalAssumptions
import Definitions.hex_01.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitW
open Formalism.L2.SG.Pf.AmpWinLoc Formalism.L2.SG.Pf.Choice
end GlobalTheory.UnitW


