-- Prove2me | Definitions.hex_5a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemLevelGrowthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemLevelGrowthStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:26:50.575944+00:00
-- url     : https://prove2.me/theorems/5ac7e24c-f01c-5b46-a7c9-68a29c868652
-- title:
--   Local System Level Growth Statement
-- statement:
--   Definitions and structural lemmas for Local System Level Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemLevelGrowthStatement.lean

import Mathlib
import Definitions.hex_86.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemLevelGrowth
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)


