-- Prove2me | Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRowsFixedByLabelTupleOpOfSumFixed
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRowsFixedByLabelTupleOpOfSumFixed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:19.527265+00:00
-- url     : https://prove2.me/theorems/132512b9-848c-5af6-b10d-b4b722466dff
-- title:
--   Mem Rows Fixed By Label Tuple Op Of Sum Fixed
-- statement:
--   Definitions and structural lemmas for Mem Rows Fixed By Label Tuple Op Of Sum Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemRowsFixedByLabelTupleOpOfSumFixed.lean

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_f8.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeffChosenRedEqRedHom
import Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ESSingleCoeffCentral
import Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvUniqueAddSmulMulComm
import Definitions.hex_16.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InflationBasic
import Definitions.hex_65.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableCoeff
import Definitions.hex_45.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralInvOfSupport
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWeakIntegralOfStronglyContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
namespace GlobalTheory.LabFix
end GlobalTheory.LabFix


