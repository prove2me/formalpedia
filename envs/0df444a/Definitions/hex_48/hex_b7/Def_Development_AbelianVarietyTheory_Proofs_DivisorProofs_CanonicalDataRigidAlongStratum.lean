-- Prove2me | Definitions.hex_48.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalDataRigidAlongStratum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalDataRigidAlongStratum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:15:29.429115+00:00
-- url     : https://prove2.me/theorems/48b7d255-ec16-55a0-9b26-76da9cde6478
-- title:
--   Canonical Data Rigid Along Stratum
-- statement:
--   Definitions and structural lemmas for Canonical Data Rigid Along Stratum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalDataRigidAlongStratum.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_77.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffPow
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseRigidityTangentVectorConstantStatement
import Definitions.hex_68.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRigiditySndEqZeroCanonicalChartStatement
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
namespace GlobalTheory.UCanon.Rigid
end GlobalTheory.UCanon.Rigid


