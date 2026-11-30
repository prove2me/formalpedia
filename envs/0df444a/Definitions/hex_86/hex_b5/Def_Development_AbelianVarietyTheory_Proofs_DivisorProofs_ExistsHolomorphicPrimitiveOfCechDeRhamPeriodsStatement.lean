-- Prove2me | Definitions.hex_86.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriodsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriodsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:30:37.823698+00:00
-- url     : https://prove2.me/theorems/86b533c6-538c-5b6a-8f92-5242f181c543
-- title:
--   Exists Holomorphic Primitive Of Cech De Rham Periods Statement
-- statement:
--   Definitions and structural lemmas for Exists Holomorphic Primitive Of Cech De Rham Periods Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHolomorphicPrimitiveOfCechDeRhamPeriodsStatement.lean

import Mathlib
import Definitions.hex_14.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriods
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


