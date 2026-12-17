-- Prove2me | Definitions.hex_c5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalPointTransportFieldMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalPointTransportFieldMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:26:29.320312+00:00
-- url     : https://prove2.me/theorems/c5a1c2d1-4ba8-5e2a-9c81-24e81c1bcd80
-- title:
--   Tautological Point Transport Field Map
-- statement:
--   Definitions and structural lemmas for Tautological Point Transport Field Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalPointTransportFieldMap.lean

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_a0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaScaledThreeValue
import Definitions.hex_9d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoEqOneAlongAxesStatement
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_86.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoCompCartesianHomValuesStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoValuesEqOfRigidifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
noncomputable section
namespace GlobalTheory.TautTransport
open GlobalTheory.HalfBC GlobalTheory.PrimCocycle
end GlobalTheory.TautTransport


