-- Prove2me | solution 1 for WeilConjectures.Etale.tensor_sections_equiv_of_pushout
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:10.483691+00:00
-- url     : https://prove2.me/submissions/d96712f1-389a-4a11-a913-b23c7d783e27

import Mathlib
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tensor_sections_equiv_of_pushout`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.Etale.PuncturedSectionAlgebra

variable {R S : Type u} [ringR : CommRing R] [ringS : CommRing S]
variable [algebraRS : Algebra R S]

lemma sectionTensorMap_tmul {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (b : Γ(X, ⊤)) (s : S) :
    letI sectionAlgebra : Algebra R Γ(X, ⊤) := (sectionRingMap f).toAlgebra
    sectionTensorMap (S := S) f (b ⊗ₜ[R] s) =
      (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop b *
        sectionRingMap (pullback.snd f (formalBaseMorphism (R := R) (S := S))) s := rfl

end WeilConjectures.Etale.PuncturedSectionAlgebra
end

end

section

set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- $\Gamma(X)\otimes_RS\cong\Gamma(X\times_R\operatorname{Spec}S)$ from a pushout square -/
theorem _root_.solution
    {R S : Type u} [ringR : CommRing R] [ringS : CommRing S] [algebraRS : Algebra R S]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (H : IsPushout (CommRingCat.ofHom (sectionRingMap f)) (CommRingCat.ofHom (algebraMap R S))
      (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop
      (CommRingCat.ofHom (sectionRingMap
        (pullback.snd f (formalBaseMorphism (R := R) (S := S)))))) :
    letI sectionAlgebra : Algebra R Γ(X, ⊤) := (sectionRingMap f).toAlgebra
    letI tensorAlgebra : Algebra S (Γ(X, ⊤) ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    letI changedAlgebra : Algebra S Γ(pullback f (formalBaseMorphism (R := R) (S := S)), ⊤) :=
      (sectionRingMap (pullback.snd f (formalBaseMorphism (R := R) (S := S)))).toAlgebra
    ∃ e : (Γ(X, ⊤) ⊗[R] S) ≃ₐ[S]
        Γ(pullback f (formalBaseMorphism (R := R) (S := S)), ⊤),
      e.toRingHom = sectionTensorMap (S := S) f ∧
      ∀ b s, e (b ⊗ₜ[R] s) =
        (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop b *
          sectionRingMap (pullback.snd f (formalBaseMorphism (R := R) (S := S))) s := by
  let g := formalBaseMorphism (R := R) (S := S)
  let sectionAlgebra : Algebra R Γ(X, ⊤) := (sectionRingMap f).toAlgebra
  let tensorAlgebra : Algebra S (Γ(X, ⊤) ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  let changedAlgebra : Algebra S Γ(pullback f g, ⊤) := (sectionRingMap (pullback.snd f g)).toAlgebra
  let Htensor := CommRingCat.isPushout_tensorProduct R Γ(X, ⊤) S
  let η := Htensor.isoIsPushout Γ(X, ⊤) (CommRingCat.of S) H
  let eRing : (Γ(X, ⊤) ⊗[R] S) ≃+* Γ(pullback f g, ⊤) := η.commRingCatIsoToRingEquiv
  have hB (b : Γ(X, ⊤)) : eRing (b ⊗ₜ[R] (1 : S)) = (pullback.fst f g).appTop b :=
    congrArg (fun a : Γ(X, ⊤) ⟶ Γ(pullback f g, ⊤) => a.hom b)
      (Htensor.inl_isoIsPushout_hom Γ(X, ⊤) (CommRingCat.of S) H)
  have hS (s : S) : eRing ((1 : Γ(X, ⊤)) ⊗ₜ[R] s) = sectionRingMap (pullback.snd f g) s :=
    congrArg (fun a : CommRingCat.of S ⟶ Γ(pullback f g, ⊤) => a.hom s)
      (Htensor.inr_isoIsPushout_hom Γ(X, ⊤) (CommRingCat.of S) H)
  have hpure (b : Γ(X, ⊤)) (s : S) : eRing (b ⊗ₜ[R] s) =
      (pullback.fst f g).appTop b * sectionRingMap (pullback.snd f g) s := by
    calc
      eRing (b ⊗ₜ[R] s) = eRing ((b ⊗ₜ[R] (1 : S)) * ((1 : Γ(X, ⊤)) ⊗ₜ[R] s)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = _ := by rw [map_mul, hB, hS]
  let e : (Γ(X, ⊤) ⊗[R] S) ≃ₐ[S] Γ(pullback f g, ⊤) :=
    { eRing with commutes' := hS }
  refine ⟨e, ?_, hpure⟩
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro b
    change eRing (b ⊗ₜ[R] (1 : S)) = sectionTensorMap (S := S) f (b ⊗ₜ[R] (1 : S))
    rw [hB, sectionTensorMap_tmul, map_one, mul_one]
  · apply RingHom.ext
    intro s
    change eRing ((1 : Γ(X, ⊤)) ⊗ₜ[R] s) = sectionTensorMap (S := S) f ((1 : Γ(X, ⊤)) ⊗ₜ[R] s)
    rw [hS, sectionTensorMap_tmul, map_one, one_mul]

end WeilConjectures.Etale
end

end
