-- Prove2me | Definitions.hex_93.hex_c3.Def_Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_RosatiTracePosStIff
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_RosatiTracePosStIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:03:58.007212+00:00
-- url     : https://prove2.me/theorems/93c3a761-270f-51fc-8286-2f275943c6b7
-- title:
--   Rosati Trace Pos St Iff
-- statement:
--   Definitions and structural lemmas for Rosati Trace Pos St Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/RosatiTracePosStIff.lean

import Mathlib
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Definitions.hex_20.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__DimEqZero_40b4adf5f58b53e3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Published
def RosatiTracePosSt : Prop := RosatiPositiveSt
namespace RosatiTracePosSt
open GlobalTheory.ThetaDetCompare GlobalTheory.ThetaCoord
variable {K : Type} [Field K] [IsAlgClosed K]
end RosatiTracePosSt
end GlobalTheory.Published


