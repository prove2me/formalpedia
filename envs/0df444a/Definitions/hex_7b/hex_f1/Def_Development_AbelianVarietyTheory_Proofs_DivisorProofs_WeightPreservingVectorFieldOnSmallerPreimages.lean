-- Prove2me | Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPreservingVectorFieldOnSmallerPreimages
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPreservingVectorFieldOnSmallerPreimages
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:37.558839+00:00
-- url     : https://prove2.me/theorems/7bf189d7-4eda-5a4c-927a-e9143225dcc9
-- title:
--   Weight Preserving Vector Field On Smaller Preimages
-- statement:
--   Definitions and structural lemmas for Weight Preserving Vector Field On Smaller Preimages, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPreservingVectorFieldOnSmallerPreimages.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_db.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartConst
import Definitions.hex_a5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueWeightDecompositionRaynaudAffineStatement
import Definitions.hex_49.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRaynaudTorusWeightFunctionOfBasicOpensStatement
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageProjectionAbelianPartStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
namespace GlobalTheory.Heat.WtSub
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} {Y : Ray oa}
end GlobalTheory.Heat.WtSub
namespace GlobalTheory.Heat.WtSub
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O}
end GlobalTheory.Heat.WtSub
namespace GlobalTheory.Heat.WtSub
end GlobalTheory.Heat.WtSub


