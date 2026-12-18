-- Prove2me | Definitions.hex_34.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:51:58.819502+00:00
-- url     : https://prove2.me/theorems/34f48e73-7f89-5a3a-b3fb-c4307c87ca51
-- title:
--   Exists Minimal Psi Coordinate Associated Fourier Power Statement
-- statement:
--   Definitions and structural lemmas for Exists Minimal Psi Coordinate Associated Fourier Power Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement.lean

import Mathlib
import Definitions.hex_0d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPower
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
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


