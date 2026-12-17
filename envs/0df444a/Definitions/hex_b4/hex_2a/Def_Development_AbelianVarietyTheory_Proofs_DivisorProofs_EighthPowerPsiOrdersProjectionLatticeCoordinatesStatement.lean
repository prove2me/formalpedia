-- Prove2me | Definitions.hex_b4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerPsiOrdersProjectionLatticeCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerPsiOrdersProjectionLatticeCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:44:53.273864+00:00
-- url     : https://prove2.me/theorems/b42a73a1-4de8-5a88-9cb8-b94839ba82ec
-- title:
--   Eighth Power Psi Orders Projection Lattice Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Psi Orders Projection Lattice Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerPsiOrdersProjectionLatticeCoordinatesStatement.lean

import Mathlib
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerPsiOrdersProjectionLatticeCoordinates
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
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


