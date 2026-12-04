-- Prove2me | Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMatrixModPlaceInFamilyInv
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMatrixModPlaceInFamilyInv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:08:00.937419+00:00
-- url     : https://prove2.me/theorems/da41662f-86c5-5dcb-b6dc-78113f3b06f8
-- title:
--   Is Matrix Mod Place In Family Inv
-- statement:
--   Definitions and structural lemmas for Is Matrix Mod Place In Family Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsMatrixModPlaceInFamilyInv.lean

import Mathlib
import Definitions.hex_0b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixModPlaceBasisChangeEqConj
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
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
namespace GlobalTheory.Mem.SymFrame
end GlobalTheory.Mem.SymFrame
namespace GlobalTheory.Mem.SymFrame
end GlobalTheory.Mem.SymFrame


