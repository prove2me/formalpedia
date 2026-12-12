-- Prove2me | Definitions.hex_64.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackEighthPowerEndomorphismsFieldPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackEighthPowerEndomorphismsFieldPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:48:31.703089+00:00
-- url     : https://prove2.me/theorems/644bee12-d211-5a1a-8e1c-8f5866673d71
-- title:
--   Exists Pullback Eighth Power Endomorphisms Field Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Pullback Eighth Power Endomorphisms Field Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullbackEighthPowerEndomorphismsFieldPointStatement.lean

import Mathlib
import Definitions.hex_e5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackEighthPowerEndomorphismsFieldPoint
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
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


