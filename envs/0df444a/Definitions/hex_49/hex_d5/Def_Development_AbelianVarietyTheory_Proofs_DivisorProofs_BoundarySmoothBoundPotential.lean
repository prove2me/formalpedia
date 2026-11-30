-- Prove2me | Definitions.hex_49.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySmoothBoundPotential
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySmoothBoundPotential
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:03:17.954125+00:00
-- url     : https://prove2.me/theorems/49d5805d-b1ce-4af9-9c99-efbaabda97d7
-- title:
--   Boundary Smooth Bound Potential
-- statement:
--   Definitions and structural lemmas for Boundary Smooth Bound Potential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySmoothBoundPotential.lean

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExistsStatement
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOnStatement
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalyticStatement
import Definitions.hex_60.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCongrOnStatement
import Definitions.hex_23.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendstoStatement
import Definitions.hex_e7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEqStatement
import Definitions.hex_8a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
namespace GlobalTheory.BdryChart
end GlobalTheory.BdryChart


