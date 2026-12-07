-- Prove2me | Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunctionLevelDataOfEqualTuplesZeroIntertwiners
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunctionLevelDataOfEqualTuplesZeroIntertwiners
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:06:45.506403+00:00
-- url     : https://prove2.me/theorems/d66a64e5-a7ba-5425-a682-b8e01a2647ce
-- title:
--   Function Level Data Of Equal Tuples Zero Intertwiners
-- statement:
--   Definitions and structural lemmas for Function Level Data Of Equal Tuples Zero Intertwiners, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FunctionLevelDataOfEqualTuplesZeroIntertwiners.lean

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_94.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneTupleRowsCuspFormsIsometricThetaLiftsStatement
import Definitions.hex_e1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupChars
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_91.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueInfFam
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
namespace GlobalTheory.Mem.RowsTies
end GlobalTheory.Mem.RowsTies


