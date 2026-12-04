-- Prove2me | Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeArgumentResidueEqWeightedSymmetricFrameSum
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeArgumentResidueEqWeightedSymmetricFrameSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T19:28:01.961496+00:00
-- url     : https://prove2.me/theorems/4a5f1a25-dcb2-5b5d-bf3b-68d1c5a44429
-- title:
--   Hecke Argument Residue Eq Weighted Symmetric Frame Sum
-- statement:
--   Definitions and structural lemmas for Hecke Argument Residue Eq Weighted Symmetric Frame Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeArgumentResidueEqWeightedSymmetricFrameSum.lean

import Mathlib
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubEwMem
import Definitions.hex_b6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDualVectorPairingSymmetricFrameModPlaceStatement
import Definitions.hex_f6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipotentDualVectorPairingSymmetricFrameModPlaceStatement
import Definitions.hex_94.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMemPlaceIdealSpanOfNeOneStatement
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameWeightedEdgeSumReindexStatement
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
noncomputable section
namespace GlobalTheory.Mem.SymChar
end GlobalTheory.Mem.SymChar


