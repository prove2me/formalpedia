-- Prove2me | Definitions.hex_dc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRigiditySndEqZeroCanonicalChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRigiditySndEqZeroCanonicalChart
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:35:04.696485+00:00
-- url     : https://prove2.me/theorems/dcfff518-2a7e-517b-837b-628195120c75
-- title:
--   Torus Rigidity Snd Eq Zero Canonical Chart
-- statement:
--   Definitions and structural lemmas for Torus Rigidity Snd Eq Zero Canonical Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusRigiditySndEqZeroCanonicalChart.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_e2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyPeriodsInCoordinatesStatement
import Definitions.hex_81.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRigidOfBase
import Definitions.hex_8e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfGrpPullbackStatement
import Definitions.hex_bb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIdentificationsAgreeConstantTangentStatement
import Definitions.hex_42.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseIdentityAlongMorphismStatement
import Definitions.hex_29.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantUnitPulledBackBundleAutomorphismStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TorRigid
open GlobalTheory.RigChart GlobalTheory.ToricData
end GlobalTheory.TorRigid


