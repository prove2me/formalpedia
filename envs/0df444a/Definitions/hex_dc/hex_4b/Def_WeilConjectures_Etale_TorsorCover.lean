-- Prove2me | Definitions.hex_dc.hex_4b.Def_WeilConjectures_Etale_TorsorCover
-- name    : WeilConjectures_Etale_TorsorCover
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:53.053394+00:00
-- url     : https://prove2.me/theorems/dc4bb083-8c3e-51d4-9bb7-ca6e0199a4b9
-- title:
--   Affine étale objects over $\operatorname{Spec}R$ and products of étale algebras
-- statement:
--   Let $Z\cong\operatorname{Spec}R$ (universe $u$).
--   - `Γa θ W`: global functions of an étale $Z$-object $W$, as an $R$-algebra (instances); étale over $R$ when $W$ is affine; `toW θ W`: the map from $\operatorname{Spec}\Gamma(W)$, surjective.
--   - `evalHom θ A i`: for a finite family of étale $R$-algebras $A_i$, the map $\operatorname{Spec}A_i\to\operatorname{Spec}\prod A_i$ of étale objects; these are monomorphisms (instance) with disjoint images covering $\operatorname{Spec}\prod A_i$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_47.hex_aa.Def_WeilConjectures_Etale_QcqsFilteredColimit
import Definitions.hex_11.hex_4d.Def_WeilConjectures_Etale_TorsorSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine étale objects over $\operatorname{Spec}R$ and products of étale algebras -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)

section Gamma

variable (W : Z.Etale)

/-- Global functions of an étale object over `Spec R`, as an `R`-algebra. -/
@[nolint unusedArguments]
def Γa (_θ : Z ≅ SpecR R) (W : Z.Etale) : Type u := Γ(W.left, ⊤)

/-- The ring structure on global functions of an étale object. Registered as an instance. -/
instance instCommRingGammaa : CommRing (Γa θ W) := inferInstanceAs (CommRing Γ(W.left, ⊤))

/-- The `R`-algebra structure on global functions of an étale object. Registered as an instance. -/
instance instAlgebraGammaa : Algebra R (Γa θ W) := (ringOf ((W.hom : W.left ⟶ Z) ≫ θ.hom)).hom.toAlgebra

variable [IsAffine W.left]

lemma specMap_algebraMap_Γa :
    Spec.map (CommRingCat.ofHom (algebraMap R (Γa θ W))) ≫ θ.inv = W.left.isoSpec.inv ≫ W.hom := by
  have h1 : (W.hom : W.left ⟶ Z) ≫ θ.hom =
      W.left.toSpecΓ ≫ Spec.map (ringOf ((W.hom : W.left ⟶ Z) ≫ θ.hom)) :=
    eq_toSpecΓ_comp _
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap R (Γa θ W))) =
      W.left.isoSpec.inv ≫ (W.hom : W.left ⟶ Z) ≫ θ.hom := by
    rw [h1, ← Scheme.isoSpec_hom, Iso.inv_hom_id_assoc]
    rfl
  rw [h2]
  simp

/-- Global functions of an affine étale object are étale over `R`. Registered as an instance. -/
instance etale_Γa : Algebra.Etale R (Γa θ W) := by
  have h : Etale (Spec.map (CommRingCat.ofHom (algebraMap R (Γa θ W)))) := by
    have e : Spec.map (CommRingCat.ofHom (algebraMap R (Γa θ W))) =
        (W.left.isoSpec.inv ≫ W.hom) ≫ θ.hom := by
      rw [← specMap_algebraMap_Γa θ W]
      simp
    rw [e]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h
  exact RingHom.etale_algebraMap.mp h

/-- The map from the spectrum of global functions to an affine étale object. -/
def toW : obj θ (Γa θ W) ⟶ W :=
  MorphismProperty.Over.homMk W.left.isoSpec.inv (specMap_algebraMap_Γa θ W).symm trivial

lemma exists_toW_eq (w : W.left) : ∃ P, (toW θ W).left P = w :=
  ⟨W.left.isoSpec.hom w, by
    change (W.left.isoSpec.hom ≫ W.left.isoSpec.inv) w = w
    rw [Iso.hom_inv_id]
    rfl⟩

end Gamma

section Pi

variable {σ : Type u} [Fintype σ] [DecidableEq σ] (A : σ → Type u) [∀ i, CommRing (A i)]
  [∀ i, Algebra R (A i)] [∀ i, Algebra.Etale R (A i)]

/-- The inclusion of the spectrum of a factor into the spectrum of a finite product. -/
def evalHom (i : σ) : obj θ (A i) ⟶ obj θ (∀ i, A i) :=
  homOf θ (Pi.evalAlgHom R A i)

lemma evalHom_left_apply (i : σ) (P : PrimeSpectrum (A i)) :
    (evalHom θ A i).left P = PrimeSpectrum.comap (Pi.evalRingHom A i) P :=
  homOf_left_apply _ P

lemma mem_range_evalHom (P : PrimeSpectrum (∀ i, A i)) (i : σ)
    (hi : (Pi.single i 1 : ∀ i, A i) ∉ P.asIdeal) : P ∈ Set.range (evalHom θ A i).left := by
  have hsurj : Function.Surjective (Pi.evalRingHom A i) := Function.surjective_eval i
  have hker : RingHom.ker (Pi.evalRingHom A i) ≤ P.asIdeal := by
    intro f hf
    have hf0 : f i = 0 := hf
    have h1 : (1 - Pi.single i 1 : ∀ i, A i) ∈ P.asIdeal := by
      have : (Pi.single i 1 : ∀ i, A i) * (1 - Pi.single i 1) = 0 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_apply, hj]
      rcases P.isPrime.mem_or_mem (this ▸ P.asIdeal.zero_mem) with h | h
      · exact absurd h hi
      · exact h
    have : f = f * (1 - Pi.single i 1) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hf0]
      · simp [Pi.single_apply, hj]
    rw [this]
    exact P.asIdeal.mul_mem_left _ h1
  have hprime := Ideal.map_isPrime_of_surjective hsurj hker
  refine ⟨⟨_, hprime⟩, ?_⟩
  rw [evalHom_left_apply]
  apply PrimeSpectrum.ext
  change Ideal.comap _ (Ideal.map _ _) = _
  rw [Ideal.comap_map_of_surjective' _ hsurj, sup_eq_left.2 hker]

lemma iUnion_range_evalHom : ⋃ i, Set.range (evalHom θ A i).left = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro P
  obtain ⟨i, hi⟩ : ∃ i, (Pi.single i 1 : ∀ i, A i) ∉ P.asIdeal := by
    by_contra h
    push Not at h
    have h1 : (∑ i, (Pi.single i 1 : ∀ i, A i)) ∈ P.asIdeal := P.asIdeal.sum_mem fun i _ ↦ h i
    rw [Finset.univ_sum_single (fun i ↦ (1 : A i))] at h1
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact Set.mem_iUnion.2 ⟨i, mem_range_evalHom θ A P i hi⟩

lemma disjoint_range_evalHom (i j : σ) (hij : i ≠ j) :
    Disjoint (Set.range (evalHom θ A i).left) (Set.range (evalHom θ A j).left) := by
  rw [Set.disjoint_left]
  rintro _ ⟨P, rfl⟩ ⟨Q, hQ⟩
  rw [evalHom_left_apply, evalHom_left_apply] at hQ
  have h1 : (Pi.single i 1 : ∀ i, A i) ∈ (PrimeSpectrum.comap (Pi.evalRingHom A j) Q).asIdeal := by
    change Pi.evalRingHom A j (Pi.single i 1) ∈ Q.asIdeal
    simp [Pi.single_apply, Ne.symm hij]
  rw [hQ] at h1
  change Pi.evalRingHom A i (Pi.single i 1) ∈ P.asIdeal at h1
  simp only [Pi.evalRingHom_apply, Pi.single_eq_same] at h1
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- The inclusion of a factor's spectrum is a monomorphism. Registered as an instance. -/
instance mono_evalHom_left (i : σ) : Mono (evalHom θ A i).left := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (A ·) i))) := inferInstance
  exact this.mono

end Pi

variable {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]

end WeilConjectures.Etale.Torsor


