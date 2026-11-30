-- Prove2me | Definitions.hex_81.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:49:23.971862+00:00
-- url     : https://prove2.me/theorems/81d5808e-a323-4170-91ab-3ed47c9c91f0
-- title:
--   Elliptic Curve Lattice Base Change Stable
-- statement:
--   Definitions and structural lemmas for Elliptic Curve Lattice Base Change Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/EllipticCurveLatticeBaseChangeStable.lean

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory
end GlobalTheory


