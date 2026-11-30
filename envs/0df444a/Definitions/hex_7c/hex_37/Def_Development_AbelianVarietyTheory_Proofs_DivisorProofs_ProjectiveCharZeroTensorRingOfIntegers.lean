-- Prove2me | Definitions.hex_7c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveCharZeroTensorRingOfIntegers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveCharZeroTensorRingOfIntegers
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:11:36.043963+00:00
-- url     : https://prove2.me/theorems/7c3789c4-a415-5af7-8e7a-cc8f0f596b15
-- title:
--   Projective Char Zero Tensor Ring Of Integers
-- statement:
--   Definitions and structural lemmas for Projective Char Zero Tensor Ring Of Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveCharZeroTensorRingOfIntegers.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
namespace GlobalTheory
theorem isReduced_charZero_tensor_ringOfIntegers (F : Type) [Field F] [NumberField F] (k : Type) [Field k]
    [CharZero k] : IsReduced (k ⊗[ℤ] 𝓞 F) := by
  haveI : Algebra.FormallyUnramified ℤ ℚ := Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors ℤ)
  haveI : Algebra.EssFiniteType ℤ ℚ := Algebra.EssFiniteType.of_isLocalization ℚ (nonZeroDivisors ℤ)
  haveI : Algebra.FormallyUnramified ℚ F := Algebra.FormallyUnramified.of_isSeparable ℚ F
  haveI : Algebra.FormallyUnramified ℤ F := Algebra.FormallyUnramified.comp ℤ ℚ F
  haveI : Algebra.EssFiniteType ℤ F := Algebra.EssFiniteType.comp ℤ ℚ F
  haveI : IsReduced (k ⊗[ℤ] F) := Algebra.FormallyUnramified.isReduced_of_field k (k ⊗[ℤ] F)
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id ℤ k) (IsScalarTower.toAlgHom ℤ (𝓞 F) F)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (IsFractionRing.injective _ _)
  exact isReduced_of_injective _ hinj
instance isSemisimpleRing_charZero_tensor_ringOfIntegers (F : Type) [Field F] [NumberField F] (k : Type) [Field k]
    [CharZero k] : IsSemisimpleRing (k ⊗[ℤ] 𝓞 F) := by
  haveI := isReduced_charZero_tensor_ringOfIntegers F k
  haveI : IsArtinianRing (k ⊗[ℤ] 𝓞 F) := IsArtinianRing.of_finite k _
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _
end GlobalTheory


