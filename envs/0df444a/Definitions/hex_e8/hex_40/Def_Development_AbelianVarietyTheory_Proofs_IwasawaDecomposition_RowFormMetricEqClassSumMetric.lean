-- Prove2me | Definitions.hex_e8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormMetricEqClassSumMetric
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormMetricEqClassSumMetric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:09:44.029189+00:00
-- url     : https://prove2.me/theorems/e840ab82-ee49-5baf-8df1-8102e8bdfbd3
-- title:
--   Row Form Metric Eq Class Sum Metric
-- statement:
--   Definitions and structural lemmas for Row Form Metric Eq Class Sum Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowFormMetricEqClassSumMetric.lean

import Mathlib
import Definitions.hex_66.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerEqOfNormSq
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IpMtTie
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_4d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PairingComplexFormsConstOnRowClassesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
namespace GlobalTheory.Mem.Df
set_option maxHeartbeats 1000000
end GlobalTheory.Mem.Df
end


