-- Prove2me | Definitions.hex_ab.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCocycleAffineOpenIsCoboundaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCocycleAffineOpenIsCoboundaryStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:12:02.253613+00:00
-- url     : https://prove2.me/theorems/ab76605e-2419-5d6a-9c3b-65e30abf4843
-- title:
--   Cech One Cocycle Affine Open Is Coboundary Statement
-- statement:
--   Definitions and structural lemmas for Cech One Cocycle Affine Open Is Coboundary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechOneCocycleAffineOpenIsCoboundaryStatement.lean

import Mathlib
import Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCocycleAffineOpenIsCoboundary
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


