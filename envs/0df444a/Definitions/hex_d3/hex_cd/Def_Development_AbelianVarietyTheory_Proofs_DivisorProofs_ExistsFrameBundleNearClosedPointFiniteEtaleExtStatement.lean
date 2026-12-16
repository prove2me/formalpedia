-- Prove2me | Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameBundleNearClosedPointFiniteEtaleExtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameBundleNearClosedPointFiniteEtaleExtStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:07:47.832076+00:00
-- url     : https://prove2.me/theorems/d3cd5fef-175e-53da-adfb-baa25619eb8a
-- title:
--   Exists Frame Bundle Near Closed Point Finite Etale Ext Statement
-- statement:
--   Definitions and structural lemmas for Exists Frame Bundle Near Closed Point Finite Etale Ext Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameBundleNearClosedPointFiniteEtaleExtStatement.lean

import Mathlib
import Definitions.hex_2d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameBundleNearClosedPointFiniteEtaleExt
import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


