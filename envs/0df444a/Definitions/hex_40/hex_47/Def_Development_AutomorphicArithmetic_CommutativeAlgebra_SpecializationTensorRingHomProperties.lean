-- Prove2me | Definitions.hex_40.hex_47.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SpecializationTensorRingHomProperties
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_SpecializationTensorRingHomProperties
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:41.157468+00:00
-- url     : https://prove2.me/theorems/4047f4e8-1868-56ed-affe-5856800ed54e
-- title:
--   Specialization Tensor Ring Hom Properties
-- statement:
--   Definitions and structural lemmas for Specialization Tensor Ring Hom Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SpecializationTensorRingHomProperties.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct
section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
noncomputable def contr (l : A →ₗ[k] k) (B : Type) [CommRing B] [Algebra k B] :
    B ⊗[k] A →ₗ[k] B :=
  (TensorProduct.rid k B).toLinearMap ∘ₗ LinearMap.lTensor B l
end


