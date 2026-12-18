-- Prove2me | Definitions.hex_cb.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_RankLeOneOfSlices
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_RankLeOneOfSlices
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:20:27.274409+00:00
-- url     : https://prove2.me/theorems/cb779bbf-92f0-5b06-98d0-aed49cae99fb
-- title:
--   Rank Le One Of Slices
-- statement:
--   Definitions and structural lemmas for Rank Le One Of Slices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/RankLeOneOfSlices.lean

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
import Definitions.hex_4e.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CuspidalIrreducibleSubrep
import Definitions.hex_75.hex_6a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearTensor
import Definitions.hex_9a.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearMap
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.J.D UpperTheory.V.Hi
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.V.Z.J.D.EigenvaluesTensorProduct
section Tensor
variable {I : Type} [Fintype I] [dI : DecidableEq I] {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
noncomputable def ev (f : ∀ i, Module.Dual ℂ (W i)) : (⨂[ℂ] i, W i) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap f)
noncomputable def slM (v : I) (f : ∀ i, Module.Dual ℂ (W i)) : MultilinearMap ℂ W (W v) :=
  _root_.UpperTheory.Reformulated.B.SpecialLinearMap.slM v f
noncomputable def sl (v : I) (f : ∀ i, Module.Dual ℂ (W i)) : (⨂[ℂ] i, W i) →ₗ[ℂ] W v :=
  PiTensorProduct.lift (slM v f)
end Tensor
section Rep
variable {I : Type} [Fintype I] [dI : DecidableEq I] {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {G : I → Type} [∀ i, Group (G i)] (τ : ∀ i, Representation ℂ (G i) (W i))
end Rep
end UpperTheory.V.Z.J.D.EigenvaluesTensorProduct


