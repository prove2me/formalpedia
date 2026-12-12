-- Prove2me | Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOnPreimageIntegralOfFiniteModelMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOnPreimageIntegralOfFiniteModelMapStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:09:20.771593+00:00
-- url     : https://prove2.me/theorems/03537cd1-1769-5ae6-82d9-50d4d03040ab
-- title:
--   Ring On Preimage Integral Of Finite Model Map Statement
-- statement:
--   Definitions and structural lemmas for Ring On Preimage Integral Of Finite Model Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingOnPreimageIntegralOfFiniteModelMapStatement.lean

import Mathlib
import Definitions.hex_81.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOnPreimageIntegralOfFiniteModelMap
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Points RatModel


