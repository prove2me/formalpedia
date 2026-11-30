-- Prove2me | Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
-- name    : GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:37:42.159799+00:00
-- url     : https://prove2.me/theorems/abb3039b-127e-48a4-b86a-721e0fe11649
-- title:
--   PTrunc Psh
-- statement:
--   Definitions and structural lemmas for PTrunc Psh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PTruncPsh.lean

import Mathlib
import Definitions.hex_34.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StatementsTruncPsh
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
noncomputable section
namespace RegChartData
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X} (R : RegChartData A)
end RegChartData
end
end GroundTheory.Heights₂.Heights.Regular


