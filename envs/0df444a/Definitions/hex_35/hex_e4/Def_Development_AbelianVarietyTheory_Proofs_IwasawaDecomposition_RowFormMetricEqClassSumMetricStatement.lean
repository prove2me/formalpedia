-- Prove2me | Definitions.hex_35.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormMetricEqClassSumMetricStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormMetricEqClassSumMetricStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:06:08.13107+00:00
-- url     : https://prove2.me/theorems/35e4162f-7447-5e81-a7a3-c16b48e56770
-- title:
--   Row Form Metric Eq Class Sum Metric Statement
-- statement:
--   Definitions and structural lemmas for Row Form Metric Eq Class Sum Metric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowFormMetricEqClassSumMetricStatement.lean

import Mathlib
import Definitions.hex_e8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormMetricEqClassSumMetric
import Definitions.hex_66.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerEqOfNormSq
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IpMtTie
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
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


