-- Prove2me | Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelianStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:13:19.789345+00:00
-- url     : https://prove2.me/theorems/86dcc5c2-3b6a-5d63-a2db-b83911fa3360
-- title:
--   Kaehler Differentials Free Coordinate Forms Abelian Statement
-- statement:
--   Definitions and structural lemmas for Kaehler Differentials Free Coordinate Forms Abelian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerDifferentialsFreeCoordinateFormsAbelianStatement.lean

import Mathlib
import Definitions.hex_25.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelian
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


