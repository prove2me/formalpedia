-- Prove2me | Definitions.hex_d3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormIntegrablePoincare
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormIntegrablePoincare
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:58:30.486387+00:00
-- url     : https://prove2.me/theorems/d3ae8636-0a2f-56fe-8018-d867c1c58527
-- title:
--   Log Norm Integrable Poincare
-- statement:
--   Definitions and structural lemmas for Log Norm Integrable Poincare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormIntegrablePoincare.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionBoundStatement
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDropOfAnalyticSetDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.LogResInt
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ENNReal
end GlobalTheory.LogResInt


