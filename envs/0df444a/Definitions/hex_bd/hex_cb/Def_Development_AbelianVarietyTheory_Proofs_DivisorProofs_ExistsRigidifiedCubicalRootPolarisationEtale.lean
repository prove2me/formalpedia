-- Prove2me | Definitions.hex_bd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedCubicalRootPolarisationEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedCubicalRootPolarisationEtale
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T22:41:53.137808+00:00
-- url     : https://prove2.me/theorems/bdcb9af9-d340-561f-8f1e-5362d8da87a8
-- title:
--   Exists Rigidified Cubical Root Polarisation Etale
-- statement:
--   Definitions and structural lemmas for Exists Rigidified Cubical Root Polarisation Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRigidifiedCubicalRootPolarisationEtale.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_f8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigLBCubical
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfMumfordBundleIsoUniversalStatement
import Definitions.hex_32.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleOfEtale
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnramifiedExtensionGroupLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
namespace GlobalTheory.PolBundleLocEt
open GlobalTheory.PolRoot GlobalTheory.PolBundleLoc
end GlobalTheory.PolBundleLocEt


