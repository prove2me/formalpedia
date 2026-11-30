-- Prove2me | Definitions.hex_02.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatchesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatchesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:28.714993+00:00
-- url     : https://prove2.me/theorems/02c91280-8b66-5329-8345-9e708b4ae2b4
-- title:
--   Arc Datum Pullback Rescaled Matches Statement
-- statement:
--   Definitions and structural lemmas for Arc Datum Pullback Rescaled Matches Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcDatumPullbackRescaledMatchesStatement.lean

import Mathlib
import Definitions.hex_e9.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatches
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData


