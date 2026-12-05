-- Prove2me | solution 1 for RingHom.Etale.quotient_span_sub_of_etale_eval2Hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:10.557327+00:00
-- url     : https://prove2.me/submissions/2e76a102-b93a-4295-ab16-051213f4f298

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `RingHom.Etale.quotient_span_sub_of_etale_eval2Hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open TensorProduct

private lemma q16s_ker_aeval {A : Type u} [CommRing A] {d : ℕ} (a : Fin d → A) :
    RingHom.ker (MvPolynomial.aeval a : MvPolynomial (Fin d) A →ₐ[A] A) =
      Ideal.span (Set.range fun i => MvPolynomial.X i - MvPolynomial.C (a i)) := by
  apply le_antisymm
  · intro p hp
    have key : ∀ q : MvPolynomial (Fin d) A,
        q - MvPolynomial.C (MvPolynomial.aeval a q) ∈
          Ideal.span (Set.range fun i => MvPolynomial.X i - MvPolynomial.C (a i)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        rw [map_add, map_add]
        convert Ideal.add_mem _ hp hq using 1
        ring
      | mul_X p n hp =>
        have hX : MvPolynomial.X n - MvPolynomial.C (a n) ∈
            Ideal.span (Set.range fun i => MvPolynomial.X i - MvPolynomial.C (a i)) :=
          Ideal.subset_span ⟨n, rfl⟩
        rw [map_mul, MvPolynomial.aeval_X, map_mul]
        convert Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X n) _ hp)
          (Ideal.mul_mem_left _ (MvPolynomial.C (MvPolynomial.aeval a p)) hX) using 1
        ring
    have h0 : MvPolynomial.aeval a p = 0 := hp
    simpa [h0] using key p
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

/-- Fixing étale coordinates at a rational value gives an étale algebra -/
theorem _root_.solution {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) {d : ℕ} (t : Fin d → B) (ht : (MvPolynomial.eval₂Hom φ t).Etale) (a : Fin d → A) :
    ((Ideal.Quotient.mk (Ideal.span (Set.range fun i => t i - φ (a i)))).comp φ).Etale := by
  classical
  let R := MvPolynomial (Fin d) A
  let ψ : R →+* B := MvPolynomial.eval₂Hom φ t
  let ε : R →ₐ[A] A := MvPolynomial.aeval a
  let J : Ideal R := RingHom.ker ε
  let _ : Algebra R B := ψ.toAlgebra
  let _ : Algebra R A := ε.toRingHom.toAlgebra
  have : Algebra.Etale R B := ht
  have hε : Function.Surjective ε := fun c => ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ _⟩

  let e0 : (R ⧸ J) ≃ₐ[R] A :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotientKerAlgEquivOfSurjective hε).toRingEquiv)
      (fun p => rfl)

  have hI : Ideal.span (Set.range fun i => t i - φ (a i)) = J.map (algebraMap R B) := by
    rw [show J = Ideal.span (Set.range fun i => MvPolynomial.X i - MvPolynomial.C (a i)) from
      q16s_ker_aeval a, Ideal.map_span, ← Set.range_comp]
    have hfun : (⇑(algebraMap R B) ∘ fun i => MvPolynomial.X i - MvPolynomial.C (a i)) =
        fun i => t i - φ (a i) := by
      funext i
      show MvPolynomial.eval₂ φ t (MvPolynomial.X i - MvPolynomial.C (a i)) = _
      simp
    rw [hfun]

  let E : (B ⧸ J.map (algebraMap R B)) ≃+* A ⊗[R] B :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B J).toRingEquiv.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B) e0).toRingEquiv).trans
      (Algebra.TensorProduct.comm R B A).toRingEquiv
  have hE : ∀ c : A, E (Ideal.Quotient.mk _ (φ c)) = algebraMap A (A ⊗[R] B) c := by
    intro c
    have hφ : φ c = algebraMap R B (MvPolynomial.C c) := (MvPolynomial.eval₂_C _ _ _).symm
    have hc : algebraMap R A (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ _
    have he1 : e0 1 = 1 := map_one e0
    calc E (Ideal.Quotient.mk _ (φ c))
        = (1 : A) ⊗ₜ[R] algebraMap R B (MvPolynomial.C c) := by
          simp only [E, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
          rw [hφ, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
          simp [he1]
      _ = (algebraMap R A (MvPolynomial.C c)) ⊗ₜ[R] (1 : B) := by
          simp only [Algebra.algebraMap_eq_smul_one]
          rw [TensorProduct.smul_tmul]
      _ = algebraMap A (A ⊗[R] B) c := by
          rw [hc]
          rfl
  rw [hI]
  let _ : Algebra A (B ⧸ J.map (algebraMap R B)) :=
    ((Ideal.Quotient.mk (J.map (algebraMap R B))).comp φ).toAlgebra
  let E' : (A ⊗[R] B) ≃ₐ[A] (B ⧸ J.map (algebraMap R B)) :=
    AlgEquiv.ofRingEquiv (f := E.symm) (fun c => by
      rw [RingEquiv.symm_apply_eq, ← hE c]
      rfl)
  have : Algebra.Etale A (B ⧸ J.map (algebraMap R B)) := Algebra.Etale.of_equiv E'
  exact this

end
