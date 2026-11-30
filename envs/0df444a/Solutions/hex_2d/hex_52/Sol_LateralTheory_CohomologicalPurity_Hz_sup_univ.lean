-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.sup_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:41.459011+00:00
-- url     : https://prove2.me/submissions/2614f383-1e7d-43bb-9b0b-36744036ede5

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution (hu : Univ (algebraMap A S) I) (hu' : Univ (algebraMap A S') I) :
    Univ (algebraMap A (S ⊗[A] S')) I := by
  intro B _ J hB ψ hIJ
  let _ : Algebra A B := ψ.toAlgebra
  obtain ⟨χ, hχ, -⟩ := hu B J hB ψ hIJ
  obtain ⟨χ', hχ', -⟩ := hu' B J hB ψ hIJ
  let f : S →ₐ[A] B := { χ with commutes' := fun a => RingHom.congr_fun hχ a }
  let g : S' →ₐ[A] B := { χ' with commutes' := fun a => RingHom.congr_fun hχ' a }
  refine ⟨(Algebra.TensorProduct.productMap f g).toRingHom, ?_, ?_⟩
  · ext a
    exact (Algebra.TensorProduct.productMap f g).commutes a
  · intro χ₁ h₁
    have hl : χ₁.comp (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := S') : S →ₐ[A] S ⊗[A] S').toRingHom = χ := by
      refine (hu B J hB ψ hIJ).unique ?_ hχ
      rw [RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, h₁]
    have hr : χ₁.comp (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := S') : S' →ₐ[A] S ⊗[A] S').toRingHom = χ' := by
      refine (hu' B J hB ψ hIJ).unique ?_ hχ'
      rw [RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, h₁]
    refine RingHom.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s s' =>
      have e : s ⊗ₜ[A] s' = Algebra.TensorProduct.includeLeft (S := A) s * Algebra.TensorProduct.includeRight s' := by
        simp
      rw [e, map_mul, map_mul]
      have a1 := RingHom.congr_fun hl s
      have a2 := RingHom.congr_fun hr s'
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at a1 a2
      rw [a1, a2]
      simp [f, g]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
end LateralTheory.CohomologicalPurity.Hz
