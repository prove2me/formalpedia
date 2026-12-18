-- Prove2me | Definitions.hex_7e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleOnDescendedGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleOnDescendedGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:54:07.815722+00:00
-- url     : https://prove2.me/theorems/7eb525dc-30a8-5de7-9b1d-a8cc86427690
-- title:
--   Exists Triple On Descended Group
-- statement:
--   Definitions and structural lemmas for Exists Triple On Descended Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTripleOnDescendedGroup.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionExtendDescendedSemiAbelianStatement
import Definitions.hex_38.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRingActionCompatibleExtendedStatement
import Definitions.hex_97.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedSymmetricCubicalBundleExtensionStatement
import Definitions.hex_e2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidCubicalExtensionPullbackOfToricChartStatement
import Definitions.hex_88.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointnessIsoExtendsDescendedGroupStatement
import Definitions.hex_8e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarisationIsoExtendsDescendedGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.DescTriple
end GlobalTheory.DescTriple


