-- Prove2me | Definitions.hex_1e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPtsEqImage
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPtsEqImage
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:19:58.204488+00:00
-- url     : https://prove2.me/theorems/1efdbdcd-c6a0-5245-a7d5-b7448caaa039
-- title:
--   Real Pts Eq Image
-- statement:
--   Definitions and structural lemmas for Real Pts Eq Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPtsEqImage.lean

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_ca.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsBaseLatticeStabilizerFixedFrameUnipote
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TypeAsm.RatIsomReal
end GlobalTheory.TypeAsm.RatIsomReal


