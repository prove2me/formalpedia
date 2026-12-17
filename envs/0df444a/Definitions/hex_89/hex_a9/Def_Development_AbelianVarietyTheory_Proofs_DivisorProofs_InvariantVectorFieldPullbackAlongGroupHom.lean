-- Prove2me | Definitions.hex_89.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPullbackAlongGroupHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPullbackAlongGroupHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:45.95333+00:00
-- url     : https://prove2.me/theorems/89a9fc41-471b-53b5-a508-f315d35dcacd
-- title:
--   Invariant Vector Field Pullback Along Group Hom
-- statement:
--   Definitions and structural lemmas for Invariant Vector Field Pullback Along Group Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantVectorFieldPullbackAlongGroupHom.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_76.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRaynaudTangentInvariantFields
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_f2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogDerivPolarizationRaynaudEqPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Heat.PullField
end GlobalTheory.Heat.PullField


