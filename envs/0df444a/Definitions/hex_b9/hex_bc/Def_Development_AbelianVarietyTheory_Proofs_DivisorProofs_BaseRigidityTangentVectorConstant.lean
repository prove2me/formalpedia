-- Prove2me | Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseRigidityTangentVectorConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseRigidityTangentVectorConstant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:42:36.421088+00:00
-- url     : https://prove2.me/theorems/b9bcb8a1-19d5-5398-aa81-aea7cbf3a4ae
-- title:
--   Base Rigidity Tangent Vector Constant
-- statement:
--   Definitions and structural lemmas for Base Rigidity Tangent Vector Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseRigidityTangentVectorConstant.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNsmulEqOfEqClosedPointDualNumbersStatement
import Definitions.hex_a3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjectMapsOfDualNumberIdentificationsStatement
import Definitions.hex_50.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberPointsPulledBackObjectFromBaseStatement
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
namespace GlobalTheory.RigBase
end GlobalTheory.RigBase


