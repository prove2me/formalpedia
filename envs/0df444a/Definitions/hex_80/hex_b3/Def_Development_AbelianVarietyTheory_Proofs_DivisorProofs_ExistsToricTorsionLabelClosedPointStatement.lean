-- Prove2me | Definitions.hex_80.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricTorsionLabelClosedPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricTorsionLabelClosedPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:53:05.984369+00:00
-- url     : https://prove2.me/theorems/80b35941-c91e-529c-bffa-3d0f4088cc7f
-- title:
--   Exists Toric Torsion Label Closed Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Toric Torsion Label Closed Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsToricTorsionLabelClosedPointStatement.lean

import Mathlib
import Definitions.hex_dc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricTorsionLabelClosedPoint
import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


