-- Prove2me | Definitions.hex_62.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealCountUnderExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealCountUnderExtensionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:03:50.434592+00:00
-- url     : https://prove2.me/theorems/62e84930-d19d-5c71-815f-3dabb17035bb
-- title:
--   Ideal Count Under Extension Statement
-- statement:
--   Definitions and structural lemmas for Ideal Count Under Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealCountUnderExtensionStatement.lean

import Mathlib
import Definitions.hex_0f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealCountUnderExtension
import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare


