-- Prove2me | Definitions.hex_8a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorWeylModuleMapsInjectiveOnPureSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorWeylModuleMapsInjectiveOnPureSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:44:32.927604+00:00
-- url     : https://prove2.me/theorems/8af16c54-af66-52f9-bae5-1f006fadc228
-- title:
--   Tensor Weyl Module Maps Injective On Pure Span
-- statement:
--   Definitions and structural lemmas for Tensor Weyl Module Maps Injective On Pure Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TensorWeylModuleMapsInjectiveOnPureSpan.lean

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
import Definitions.hex_50.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TensorTypesRealPlacesEquivSpanWeylModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
namespace GlobalTheory.TenInj
noncomputable def tenMap {ι : Type} [Fintype ι] {n : ℕ} {V : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
    (j : ∀ τ, V τ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ) :
    (⨂[ℂ] τ, V τ) →ₗ[ℂ] MvPolynomial (ι × Fin n × Fin n) ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ ι (MvPolynomial (ι × Fin n × Fin n) ℂ)).compLinearMap
    (fun τ => (MvPolynomial.rename (Prod.mk τ)).toLinearMap ∘ₗ j τ))
end GlobalTheory.TenInj


