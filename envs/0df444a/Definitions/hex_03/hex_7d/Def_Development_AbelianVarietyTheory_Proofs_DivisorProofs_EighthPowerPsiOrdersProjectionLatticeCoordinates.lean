-- Prove2me | Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerPsiOrdersProjectionLatticeCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerPsiOrdersProjectionLatticeCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:37:41.689715+00:00
-- url     : https://prove2.me/theorems/037d7558-4717-5199-8bc2-7e7f3273ead9
-- title:
--   Eighth Power Psi Orders Projection Lattice Coordinates
-- statement:
--   Definitions and structural lemmas for Eighth Power Psi Orders Projection Lattice Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerPsiOrdersProjectionLatticeCoordinates.lean

import Mathlib
import Definitions.hex_90.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsEighthPowerProjectionsStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenMap
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsTauCoord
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
noncomputable section
namespace GlobalTheory.Poinc.E8Lattice
end GlobalTheory.Poinc.E8Lattice


