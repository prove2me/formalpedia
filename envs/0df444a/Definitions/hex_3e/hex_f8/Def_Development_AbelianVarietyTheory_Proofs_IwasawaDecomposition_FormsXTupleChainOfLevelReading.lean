-- Prove2me | Definitions.hex_3e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsXTupleChainOfLevelReading
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsXTupleChainOfLevelReading
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T14:02:14.519671+00:00
-- url     : https://prove2.me/theorems/3ef8f62a-fc91-5425-8197-49d83d21d629
-- title:
--   Forms XTuple Chain Of Level Reading
-- statement:
--   Definitions and structural lemmas for Forms XTuple Chain Of Level Reading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsXTupleChainOfLevelReading.lean

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_2b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EWtApply
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_86.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormsWeightEqParameterSubRhoStatement
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainComplexFormsEqAlgebraicModularFormsStatement
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainFormsRationalIffFrameValuesStatement
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleIntegralFormsRowPlaceByPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
end


