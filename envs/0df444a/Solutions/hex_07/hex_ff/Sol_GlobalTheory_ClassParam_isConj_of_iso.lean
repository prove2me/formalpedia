-- Prove2me | solution 1 for GlobalTheory.ClassParam.isConj_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T13:03:12.907394+00:00
-- url     : https://prove2.me/submissions/5e248fa3-c73e-4e02-80fd-55229289fe09

import Mathlib
import Definitions.hex_67.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PlusPolynomialInclusion
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Theorems.hex_f5.hex_d9.Thm_GlobalTheory_ClassParam_exists_UJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial TensorProduct Matrix Formalism.UG
open GlobalTheory GlobalTheory.ClassParam
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}
variable {σ : A →+* A} {τ : B →+* B} {α : B} {b : Module.Basis (Fin r) A B}
  {J : Matrix (Fin r) (Fin r) A}
namespace GlobalTheory.ClassParam
theorem _root_.solution {x : B} {φ φ' : B ≃ₗ[A] (Fin r → A)} (h : Iso σ τ J x φ)
    (h' : Iso σ τ J x φ') {g g' : UJ σ J}
    (hg : Intw α ((g : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) φ)
    (hg' : Intw α ((g' : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) φ') : IsConj g g' := by
  obtain ⟨t, ht⟩ := exists_UJ σ J (φ.symm ≪≫ₗ φ') (by
    intro u u'
    have h2 := h (φ.symm u') (φ.symm u)
    rw [← h'] at h2
    simpa using h2.symm)
  rw [isConj_iff]
  refine ⟨t, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply Units.ext
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun u => ?_
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  rw [ht, hg, hg', ht]
  simp
end GlobalTheory.ClassParam
