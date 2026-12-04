-- Prove2me | Definitions.hex_9b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodOperatorSpectrumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodOperatorSpectrumStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:33:57.229039+00:00
-- url     : https://prove2.me/theorems/9b43f709-fa9e-5274-9337-f6e243ed4f5a
-- title:
--   Good Operator Spectrum Statement
-- statement:
--   Definitions and structural lemmas for Good Operator Spectrum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodOperatorSpectrumStatement.lean

import Mathlib
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodOperatorSpectrum
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_21.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SpOfRwRange
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinPinned
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.Lev Formalism.L2.Theta NumberField MeasureTheory GlobalTheory.Mem.SJ Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


