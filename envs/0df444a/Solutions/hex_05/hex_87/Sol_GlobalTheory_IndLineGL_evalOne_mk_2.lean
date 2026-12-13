-- Prove2me | solution 2 for GlobalTheory.IndLineGL.evalOne_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:43:40.163483+00:00
-- url     : https://prove2.me/submissions/0c5e3f1b-a2cf-404f-9b8e-40cecd488715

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
theorem solution {n m : ℕ} (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) {P P₁ : Type} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup P₁] [Module ℂ P₁] {π : Representation ℂ (GL (Fin n) k) P}
    {σ₁ : Representation ℂ (GL (Fin m) k) P₁} {ξ₁ ξ₂ : kˣ →* ℂˣ} {A : P →ₗ[ℂ] (GL (Fin n) k → P₁)}
    (hA : IsGLIndMap e π σ₁ ξ₁ ξ₂ A) (x : P) :
    (evalOne e hA).toLinearMap (Submodule.Quotient.mk x) = A x 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evalOne; try unfold toLinearMap; try unfold Submodule.Quotient.mk; first | rfl | omega | ring | norm_num | simp_all | grind)
