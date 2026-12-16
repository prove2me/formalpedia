-- Prove2me | Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsConstantCompletedLocalRingClosedPoiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsConstantCompletedLocalRingClosedPoiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:51:48.908329+00:00
-- url     : https://prove2.me/theorems/e1252d1e-6d5d-545d-9122-dad4b10aff42
-- title:
--   Torsion Labels Constant Completed Local Ring Closed Poi Statement
-- statement:
--   Definitions and structural lemmas for Torsion Labels Constant Completed Local Ring Closed Poi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelsConstantCompletedLocalRingClosedPoiStatement.lean

import Mathlib
import Definitions.hex_67.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsConstantCompletedLocalRingClosedPoi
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


