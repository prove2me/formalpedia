-- Prove2me | Definitions.hex_09.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:55.787159+00:00
-- url     : https://prove2.me/theorems/093bc1b7-ef06-5099-b04a-398792514e42
-- title:
--   Separable Of Map
-- statement:
--   Definitions and structural lemmas for Separable Of Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/SeparableOfMap.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
import Definitions.hex_95.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RepNmSucc
import Definitions.hex_a5.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ExistsNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {σ : R ≃ₐ[k] R} {q n : ℕ}
variable {A : Type} [CommRing A] [Algebra k A]
def phi (b : Module.Basis (Fin n) k A) : A ⊗[k] R →+* Matrix (Fin n) (Fin n) R :=
  (Algebra.leftMulMatrix (Algebra.TensorProduct.basis R b)).toRingHom.comp
    (Algebra.TensorProduct.comm k A R).toRingEquiv.toRingHom
end
end UpperTheory.ConvolutionTheory.D


