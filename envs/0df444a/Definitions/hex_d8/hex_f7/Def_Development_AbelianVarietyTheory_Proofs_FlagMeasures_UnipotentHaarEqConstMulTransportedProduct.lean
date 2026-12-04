-- Prove2me | Definitions.hex_d8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentHaarEqConstMulTransportedProduct
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentHaarEqConstMulTransportedProduct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:42:46.41611+00:00
-- url     : https://prove2.me/theorems/d8f79c26-c793-50e6-a922-cdf512cf4997
-- title:
--   Unipotent Haar Eq Const Mul Transported Product
-- statement:
--   Definitions and structural lemmas for Unipotent Haar Eq Const Mul Transported Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentHaarEqConstMulTransportedProduct.lean

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_01.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
  Formalism.L2.SG.Pf.AmpWinLoc Formalism.L2.SG.Pf.WuDec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


