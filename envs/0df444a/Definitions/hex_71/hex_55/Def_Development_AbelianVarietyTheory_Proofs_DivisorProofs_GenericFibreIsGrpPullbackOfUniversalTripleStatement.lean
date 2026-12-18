-- Prove2me | Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreIsGrpPullbackOfUniversalTripleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreIsGrpPullbackOfUniversalTripleStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:05:12.819523+00:00
-- url     : https://prove2.me/theorems/7155ebcb-91ad-541b-84b8-e2bd44a391a7
-- title:
--   Generic Fibre Is Grp Pullback Of Universal Triple Statement
-- statement:
--   Definitions and structural lemmas for Generic Fibre Is Grp Pullback Of Universal Triple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreIsGrpPullbackOfUniversalTripleStatement.lean

import Mathlib
import Definitions.hex_e5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreIsGrpPullbackOfUniversalTriple
import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


