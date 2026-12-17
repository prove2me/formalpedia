-- Prove2me | Definitions.hex_b7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudCoordinateConstantAdditiveInCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudCoordinateConstantAdditiveInCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:51.867845+00:00
-- url     : https://prove2.me/theorems/b7c5b5cd-9506-5b77-ba3f-3a5a835ca2ac
-- title:
--   Raynaud Coordinate Constant Additive In Character
-- statement:
--   Definitions and structural lemmas for Raynaud Coordinate Constant Additive In Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RaynaudCoordinateConstantAdditiveInCharacter.lean

import Definitions.hex_10.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkDerField
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeatConn
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatConn
end GlobalTheory.HeatConn


