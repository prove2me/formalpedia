-- Prove2me | Definitions.hex_11.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeeperLevelIffMatricesModPlaceSymmetric
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeeperLevelIffMatricesModPlaceSymmetric
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:12:41.241508+00:00
-- url     : https://prove2.me/theorems/119959e6-820a-5c16-b0a1-a9e36fa09658
-- title:
--   Mem Deeper Level Iff Matrices Mod Place Symmetric
-- statement:
--   Definitions and structural lemmas for Mem Deeper Level Iff Matrices Mod Place Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemDeeperLevelIffMatricesModPlaceSymmetric.lean

import Mathlib
import Definitions.hex_26.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymAllowed
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_cb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InModIffForallPlaceMemSpanModuloStatement
import Definitions.hex_ac.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameMatrixMemUnipotentIffColumnSpanStatement
import Definitions.hex_75.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPositionColumnCondIffCongruenceConjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.GroupLoc
end GlobalTheory.Mem.GroupLoc


