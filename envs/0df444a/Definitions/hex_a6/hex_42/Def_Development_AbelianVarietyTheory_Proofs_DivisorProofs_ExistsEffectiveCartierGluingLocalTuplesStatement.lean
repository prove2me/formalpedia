-- Prove2me | Definitions.hex_a6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffectiveCartierGluingLocalTuplesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffectiveCartierGluingLocalTuplesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:08:50.753514+00:00
-- url     : https://prove2.me/theorems/a642ad1e-aec3-514b-a7ab-d96503e4911e
-- title:
--   Exists Effective Cartier Gluing Local Tuples Statement
-- statement:
--   Definitions and structural lemmas for Exists Effective Cartier Gluing Local Tuples Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEffectiveCartierGluingLocalTuplesStatement.lean

import Mathlib
import Definitions.hex_cd.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffectiveCartierGluingLocalTuples
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical


