-- Prove2me | Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:16:30.06213+00:00
-- url     : https://prove2.me/theorems/3009c120-cbb5-5e7a-89f4-449bb9e25508
-- title:
--   Statements Proj Line Ample
-- statement:
--   Definitions and structural lemmas for Statements Proj Line Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsProjLineAmple.lean

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
def ProjLineAmple.Statement : Prop :=
  ∀ A : HermLine (PBlk 2), IsSmoothHerm A → 0 < A.a () → AmpleOnGenericFibre (⊥ : Ideal (MRing (PBlk 2))) A
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


