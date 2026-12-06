-- Prove2me | Definitions.hex_b9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeUnipotentIntegralNormalisedHaarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeUnipotentIntegralNormalisedHaarStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:51:08.762812+00:00
-- url     : https://prove2.me/theorems/b9018ac0-57f2-58ce-b84b-79d2ea1f797f
-- title:
--   Covolume Unipotent Integral Normalised Haar Statement
-- statement:
--   Definitions and structural lemmas for Covolume Unipotent Integral Normalised Haar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeUnipotentIntegralNormalisedHaarStatement.lean

import Mathlib
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeUnipotentIntegralNormalisedHaar
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar


