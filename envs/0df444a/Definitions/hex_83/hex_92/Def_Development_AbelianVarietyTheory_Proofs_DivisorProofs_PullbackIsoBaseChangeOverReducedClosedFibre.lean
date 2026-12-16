-- Prove2me | Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackIsoBaseChangeOverReducedClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackIsoBaseChangeOverReducedClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:07.789631+00:00
-- url     : https://prove2.me/theorems/83925823-fafb-5065-b885-2011f5467787
-- title:
--   Pullback Iso Base Change Over Reduced Closed Fibre
-- statement:
--   Definitions and structural lemmas for Pullback Iso Base Change Over Reduced Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackIsoBaseChangeOverReducedClosedFibre.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_97.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFactorResidueFieldOfClosedPoint
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfIsIsoOnGeometricFibresOfSmoothStatement
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftImmersionOfReducedStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointRangeEqFixedGroupImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


