-- Prove2me | Definitions.hex_cf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerProjectionsExtendUniformisedGroupsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerProjectionsExtendUniformisedGroupsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:37:32.461743+00:00
-- url     : https://prove2.me/theorems/cf0ea849-042f-54e7-af78-50ca302d9442
-- title:
--   Eighth Power Projections Extend Uniformised Groups Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Projections Extend Uniformised Groups Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerProjectionsExtendUniformisedGroupsStatement.lean

import Mathlib
import Definitions.hex_8d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerProjectionsExtendUniformisedGroups
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


