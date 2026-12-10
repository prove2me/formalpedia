-- Prove2me | Definitions.hex_45.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackPrimitiveCrystallineClassEpsPartI
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackPrimitiveCrystallineClassEpsPartI
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T11:55:15.845045+00:00
-- url     : https://prove2.me/theorems/45253251-595d-5e2e-896a-41e6b277635b
-- title:
--   Tangent Pullback Primitive Crystalline Class Eps Part I
-- statement:
--   Definitions and structural lemmas for Tangent Pullback Primitive Crystalline Class Eps Part I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPullbackPrimitiveCrystallineClassEpsPartI.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveStructureOfPrimitiveDeRhamClassStatement
import Definitions.hex_83.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnPointsIsCocycleAndEvalEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.PtExt
variable {R : Type} [CommRing R]
end GlobalTheory.PtExt


