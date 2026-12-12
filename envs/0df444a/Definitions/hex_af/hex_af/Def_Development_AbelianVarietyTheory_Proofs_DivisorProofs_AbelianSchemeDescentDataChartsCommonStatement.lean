-- Prove2me | Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:10:59.107312+00:00
-- url     : https://prove2.me/theorems/afaf01dc-f226-59dd-a147-8f514928eb5d
-- title:
--   Abelian Scheme Descent Data Charts Common Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Descent Data Charts Common Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDescentDataChartsCommonStatement.lean

import Mathlib
import Definitions.hex_5a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommon
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc


