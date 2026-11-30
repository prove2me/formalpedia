-- Prove2me | Definitions.hex_14.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyTensorFormProperties
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyTensorFormProperties
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:16.977679+00:00
-- url     : https://prove2.me/theorems/14c5a752-fcb5-471b-aba2-40a65a164783
-- title:
--   Left Translate Matrix Poly Tensor Form Properties
-- statement:
--   Definitions and structural lemmas for Left Translate Matrix Poly Tensor Form Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/LeftTranslateMatrixPolyTensorFormProperties.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def tensorForm (n : ℕ) (b : Fin n → ι) : ((Fin n → ι) → ℂ) →ₗ[ℂ] MvPolynomial (ι × ι) ℂ :=
  ∑ a : Fin n → ι, (LinearMap.proj a).smulRight (∏ k, MvPolynomial.X (a k, b k))
end GlobalTheory.ClassFin


