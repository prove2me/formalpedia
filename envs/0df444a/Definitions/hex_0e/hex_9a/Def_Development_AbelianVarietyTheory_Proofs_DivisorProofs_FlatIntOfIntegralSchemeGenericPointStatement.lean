-- Prove2me | Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntOfIntegralSchemeGenericPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntOfIntegralSchemeGenericPointStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:14:16.985059+00:00
-- url     : https://prove2.me/theorems/0e9a0190-9b09-5aaf-9166-2acb93899bc0
-- title:
--   Flat Int Of Integral Scheme Generic Point Statement
-- statement:
--   Definitions and structural lemmas for Flat Int Of Integral Scheme Generic Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatIntOfIntegralSchemeGenericPointStatement.lean

import Mathlib
import Definitions.hex_56.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntOfIntegralSchemeGenericPoint
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep


