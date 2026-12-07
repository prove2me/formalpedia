-- Prove2me | solution 1 for GlobalTheory.IndLineGL.evalOne_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:04.644411+00:00
-- url     : https://prove2.me/submissions/83918902-be44-46ba-83d7-4fff7b39bc15

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_b2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomLeviTgtBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL
theorem _root_.solution {n m : ℕ} (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) {P P₁ : Type} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup P₁] [Module ℂ P₁] {π : Representation ℂ (GL (Fin n) k) P}
    {σ₁ : Representation ℂ (GL (Fin m) k) P₁} {ξ₁ ξ₂ : kˣ →* ℂˣ} {A : P →ₗ[ℂ] (GL (Fin n) k → P₁)}
    (hA : IsGLIndMap e π σ₁ ξ₁ ξ₂ A) (x : P) :
    (evalOne e hA).toLinearMap (Submodule.Quotient.mk x) = A x 1 := rfl
end GlobalTheory.IndLineGL
