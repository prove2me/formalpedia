-- Prove2me | Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange
-- name    : WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:46.486434+00:00
-- url     : https://prove2.me/theorems/4ff05bf1-f7df-5238-8b65-0c11a9e1be29
-- title:
--   Base change of a punctured spectrum from $A\{t\}$ to $A[[t]]$
-- statement:
--   Let $A$ be a local ring, $A\{t\}$ the henselization of $A[t]$ at $(\mathfrak m_A,t)$, and $e$ an isomorphism between the $t$-adic completion of $A\{t\}$ and $A[[t]]$. Let $R\to S$ be a ring map, $g:\operatorname{Spec}S\to\operatorname{Spec}R$ (`formalBaseMorphism`).
--
--   - `formalCompletionMap A e`: the ring map $A\{t\}\to A[[t]]$ (completion, then $e$);
--   - `completedPuncturedOpen U`: the preimage $g^{-1}(U)$ of an open $U\subseteq\operatorname{Spec}R$;
--   - `completedCover π`: for $\pi:V'\to U$, the fibre product $V'\times_{\operatorname{Spec}R}\operatorname{Spec}S$, with `completedCoverToOpen π` to $g^{-1}(U)$ (compatible with restriction and inclusion);
--   - `sectionTensorMap f`: for $f:X\to\operatorname{Spec}R$, the ring map $\Gamma(X,\mathcal O)\otimes_RS\to\Gamma(X\times_{\operatorname{Spec}R}\operatorname{Spec}S,\mathcal O)$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.3 and its proof, the formula $\Gamma(\hat V',\mathcal O)=B\otimes_{A\{T\}}A[[T]]$, pp. 60–62 (PDF pp. 65–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a punctured spectrum from $A\{t\}$ to $A[[t]]$ -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.Etale.PuncturedSectionAlgebra

/-- The ring map from the henselization `A{t}` to `A[[t]]`, through the `t`-adic completion and the given isomorphism. -/
def formalCompletionMap (A : Type u) [hA : CommRing A] [hLocal : IsLocalRing A]
    (e : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A) : Polynomial.henselianOrigin A →+* PowerSeries A :=
  e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
    (AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)))

variable {R S : Type u} [ringR : CommRing R] [ringS : CommRing S]
variable [algebraRS : Algebra R S]

/-- The morphism `Spec S ⟶ Spec R` induced by the algebra map. -/
abbrev formalBaseMorphism : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- The preimage of an open of `Spec R` in `Spec S`. -/
def completedPuncturedOpen (U : (Spec (.of R)).Opens) : (Spec (.of S)).Opens :=
  formalBaseMorphism (R := R) (S := S) ⁻¹ᵁ U

/-- The base change of a scheme over an open of `Spec R` to `Spec S`. -/
abbrev completedCover {U : (Spec (.of R)).Opens} {Vprime : Scheme.{u}}
    (π : Vprime ⟶ U.toScheme) : Scheme.{u} :=
  pullback (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S))

/-- The projection from the base-changed cover to the preimage of the open. -/
def completedCoverToOpen {U : (Spec (.of R)).Opens} {Vprime : Scheme.{u}}
    (π : Vprime ⟶ U.toScheme) :
    completedCover (S := S) π ⟶ (completedPuncturedOpen (S := S) U).toScheme :=
  (isPullback_morphismRestrict (formalBaseMorphism (R := R) (S := S)) U).lift
    (pullback.fst (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S)) ≫ π)
    (pullback.snd (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S)))
    (by simpa only [Category.assoc] using
      (pullback.condition (f := π ≫ U.ι) (g := formalBaseMorphism (R := R) (S := S))))

@[reassoc]
lemma completedCoverToOpen_restrict {U : (Spec (.of R)).Opens} {Vprime : Scheme.{u}}
    (π : Vprime ⟶ U.toScheme) :
    completedCoverToOpen (S := S) π ≫ (formalBaseMorphism (R := R) (S := S) ∣_ U) =
      pullback.fst (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S)) ≫ π :=
  IsPullback.lift_fst _ _ _ _

@[reassoc]
lemma completedCoverToOpen_inclusion {U : (Spec (.of R)).Opens} {Vprime : Scheme.{u}}
    (π : Vprime ⟶ U.toScheme) :
    completedCoverToOpen (S := S) π ≫ (completedPuncturedOpen (S := S) U).ι =
      pullback.snd (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S)) :=
  IsPullback.lift_snd _ _ _ _

lemma sectionRingMap_baseChange {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    CommRingCat.ofHom (sectionRingMap f) ≫
        (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop =
      CommRingCat.ofHom (algebraMap R S) ≫
        CommRingCat.ofHom (sectionRingMap
          (pullback.snd f (formalBaseMorphism (R := R) (S := S)))) := by
  let g := formalBaseMorphism (R := R) (S := S)
  change (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ (pullback.fst f g).appTop =
    CommRingCat.ofHom (algebraMap R S) ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
      (pullback.snd f g).appTop
  calc
    (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ (pullback.fst f g).appTop =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (pullback.fst f g ≫ f).appTop := by
      rw [Scheme.Hom.comp_appTop]
    _ = (Scheme.ΓSpecIso (.of R)).inv ≫ (pullback.snd f g ≫ g).appTop := by
      rw [pullback.condition]
    _ = CommRingCat.ofHom (algebraMap R S) ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
        (pullback.snd f g).appTop := by
      simpa only [Scheme.Hom.comp_appTop, Category.assoc] using
        congrArg (fun h => h ≫ (pullback.snd f g).appTop)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S))).symm

/-- The ring map from `Γ(X) ⊗[R] S` to the global sections of the base change of `X` to `Spec S`. -/
def sectionTensorMap {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    letI sectionAlgebra : Algebra R Γ(X, ⊤) := (sectionRingMap f).toAlgebra
    (Γ(X, ⊤) ⊗[R] S) →+* Γ(pullback f (formalBaseMorphism (R := R) (S := S)), ⊤) := by
  let g := formalBaseMorphism (R := R) (S := S)
  letI sectionAlgebra : Algebra R Γ(X, ⊤) := (sectionRingMap f).toAlgebra
  letI changedSectionAlgebra : Algebra S Γ(pullback f g, ⊤) :=
    (sectionRingMap (pullback.snd f g)).toAlgebra
  letI changedBaseAlgebra : Algebra R Γ(pullback f g, ⊤) :=
    ((sectionRingMap (pullback.snd f g)).comp (algebraMap R S)).toAlgebra
  letI changedScalarTower : IsScalarTower R S Γ(pullback f g, ⊤) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let b : Γ(X, ⊤) →ₐ[R] Γ(pullback f g, ⊤) :=
    { __ := (pullback.fst f g).appTop.hom
      commutes' := fun r =>
        congrArg (fun h : CommRingCat.of R ⟶ Γ(pullback f g, ⊤) => h.hom r)
          (sectionRingMap_baseChange (S := S) f) }
  exact (Algebra.TensorProduct.productMap b
    (IsScalarTower.toAlgHom R S Γ(pullback f g, ⊤))).toRingHom

end WeilConjectures.Etale.PuncturedSectionAlgebra


