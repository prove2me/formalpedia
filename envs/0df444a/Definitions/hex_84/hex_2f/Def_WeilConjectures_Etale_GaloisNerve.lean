-- Prove2me | Definitions.hex_84.hex_2f.Def_WeilConjectures_Etale_GaloisNerve
-- name    : WeilConjectures_Etale_GaloisNerve
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:52.942249+00:00
-- url     : https://prove2.me/theorems/842f76d5-aaf7-5308-bfa1-cf4809a0295a
-- title:
--   The Čech nerve of a Galois covering splits into sheets indexed by the Galois group
-- statement:
--   Let $K\subseteq A\subseteq B$ be finite separable extensions with $B/A$ Galois, $G=\operatorname{Gal}(B/A)$.
--   - `delta g`: the indicator $\iota\to B$ of $g$; every prime ideal of a finite product of copies of a field $B$ is the kernel of an evaluation (`exists_eq_ker_eval`).
--   - `autHom τ`: the automorphism of the étale object $\operatorname{Spec}B$ induced by $\tau\in G$; it lies over $\operatorname{Spec}A$.
--   - `sheet σ g`: for $g:\{0,\dots,n-1\}\to G$, the morphism $\operatorname{Spec}B\to$ ($n$-th nerve) whose components are the partial products of $g$; it is a monomorphism (instance `mono_sheet`), the sheets are pairwise disjoint and cover the nerve.
--   - For every abelian sheaf $H$ on $(\operatorname{Spec}K)_{ét}$, restriction to the sheets identifies $H(\text{nerve})$ with $\prod_{g\in G^n}H(\operatorname{Spec}B)$ (`bijective_sheet`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_b5.Def_WeilConjectures_Etale_Disjoint
import Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech
import Definitions.hex_c8.hex_87.Def_WeilConjectures_GaloisCohomology_AmitsurComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Čech nerve of a Galois covering splits into sheets indexed by the Galois group -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.GaloisCech

open WeilConjectures.GaloisCohomology

set_option backward.isDefEq.respectTransparency.types false

section Primes

variable {ι B : Type} [Finite ι] [Field B] [DecidableEq ι]

/-- The indicator function of `g`, as an element of a product of copies of `B`. -/
def delta (g : ι) : ι → B := Pi.single g 1

lemma exists_eq_ker_eval (P : Ideal (ι → B)) [hP : P.IsPrime] :
    ∃ g, P = RingHom.ker (Pi.evalRingHom (fun _ ↦ B) g) := by
  have := Fintype.ofFinite ι
  have hsum : ∑ g : ι, delta (B := B) g = 1 := by
    ext x
    simp [delta, Finset.sum_apply, Pi.single_apply]
  obtain ⟨g, -, hg⟩ : ∃ g ∈ (Finset.univ : Finset ι), delta (B := B) g ∉ P := by
    by_contra h
    push Not at h
    exact hP.ne_top ((P.eq_top_iff_one).2 (hsum ▸ P.sum_mem fun g _ ↦ h g (Finset.mem_univ g)))
  have hmul : ∀ f : ι → B, f * delta g = (fun _ ↦ f g) * delta g := fun f ↦ by
    ext x
    by_cases hx : x = g
    · subst hx; simp [delta]
    · simp [delta, hx]
  refine ⟨g, le_antisymm (fun f hf ↦ ?_) (fun f hf ↦ ?_)⟩
  · rw [RingHom.mem_ker, Pi.evalRingHom_apply]
    by_contra hfg
    have hmem : (fun _ ↦ (f g)⁻¹) * (f * delta g) ∈ P := P.mul_mem_left _ (P.mul_mem_right _ hf)
    have : (fun _ ↦ (f g)⁻¹) * (f * delta g) = delta (B := B) g := by
      rw [hmul, ← mul_assoc]
      ext x
      simp [inv_mul_cancel₀ hfg]
    exact hg (this ▸ hmem)
  · rw [RingHom.mem_ker, Pi.evalRingHom_apply] at hf
    have h0 : f * delta g = 0 := by rw [hmul, hf]; ext; simp
    exact (hP.mem_or_mem (h0 ▸ P.zero_mem)).resolve_right hg

end Primes

lemma mono_specMap_of_surjective {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (h : Function.Surjective f) : Mono (Spec.map (CommRingCat.ofHom f)) := by
  have : Epi (CommRingCat.ofHom f) := ConcreteCategory.epi_of_surjective _ h
  have : Mono (CommRingCat.ofHom f).op := inferInstance
  exact Scheme.Spec.map_mono (CommRingCat.ofHom f).op

lemma scheme_iso_inv_hom_apply {X Y : Scheme} (e : X ≅ Y) (x : X) : e.inv (e.hom x) = x := by
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

lemma scheme_comp_apply {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) :=
  Scheme.Hom.comp_apply f g x

section Sheets

variable (K : Type) [Field K] (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B]
  [Algebra A B] [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B] [FiniteDimensional A B] [IsGalois A B]

/-- The automorphism of `Spec B` induced by a Galois automorphism. -/
def autHom (τ : Gal(B/A)) : etaleObj K B ⟶ etaleObj K B :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (τ : B →+* B))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp [IsScalarTower.algebraMap_apply K A B]) trivial

omit [FiniteDimensional A B] [IsGalois A B] in
lemma autHom_etaleHom (τ : Gal(B/A)) : autHom K A B τ ≫ etaleHom K A B = etaleHom K A B := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  simp

variable (n : ℕ)

/-- The sheet of the Čech nerve indexed by a tuple of Galois automorphisms. -/
def sheet (σ : Fin (n + 1) → (galoisFamily K A B).ι) (g : Fin n → Gal(B/A)) :
    etaleObj K B ⟶ Cech.nerve (galoisFamily K A B) σ :=
  WidePullback.lift (etaleHom K A B) (fun k ↦ autHom K A B (Fin.partialProd g k))
    (fun _ ↦ autHom_etaleHom K A B _)

lemma sheet_left (σ : Fin (n + 1) → (galoisFamily K A B).ι) (g : Fin n → Gal(B/A)) :
    (sheet K A B n σ g).left ≫ (nerveIso K A B n σ).hom =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B) g)) := by
  apply (isLimitOfPreserves Scheme.Spec (ringConeIsLimit A B n)).hom_ext
  rintro (_ | k)
  · change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Rn A B n))) =
      _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Rn A B n)))
    rw [Category.assoc, nerveIso_hom_base]
    have h1 : sheet K A B n σ g ≫ Cech.base (galoisFamily K A B) σ = etaleHom K A B :=
      WidePullback.lift_base _ _ _ _
    calc (sheet K A B n σ g).left ≫ (Cech.base (galoisFamily K A B) σ).left
        = (sheet K A B n σ g ≫ Cech.base (galoisFamily K A B) σ).left := rfl
      _ = (etaleHom K A B).left := by rw [h1]
      _ = _ := Spec.map_comp (CommRingCat.ofHom (algebraMap A (Rn A B n)))
          (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B) g))
  · change _ ≫ Spec.map (CommRingCat.ofHom (ιn A B n k).toRingHom) =
      _ ≫ Spec.map (CommRingCat.ofHom (ιn A B n k).toRingHom)
    rw [Category.assoc, nerveIso_hom_proj]
    have h1 : sheet K A B n σ g ≫ Cech.proj (galoisFamily K A B) σ k =
        autHom K A B (Fin.partialProd g k) := WidePullback.lift_π _ _ _ _ k
    have h2 := congr_arg (fun f : etaleObj K B ⟶ etaleObj K B ↦ f.left) h1
    exact h2.trans (Spec.map_comp (CommRingCat.ofHom (ιn A B n k).toRingHom)
      (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B) g)))

lemma sheet_left' (σ : Fin (n + 1) → (galoisFamily K A B).ι) (g : Fin n → Gal(B/A)) :
    (sheet K A B n σ g).left =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B) g)) ≫ (nerveIso K A B n σ).inv :=
  (Iso.eq_comp_inv _).2 (sheet_left K A B n σ g)

set_option backward.isDefEq.respectTransparency.types true in
/-- Each sheet is a monomorphism into the nerve. Registered as an instance. -/
instance mono_sheet (σ : Fin (n + 1) → (galoisFamily K A B).ι) (g : Fin n → Gal(B/A)) :
    Mono (sheet K A B n σ g) := by
  have : Mono (sheet K A B n σ g).left := by
    rw [sheet_left']
    have h1 := mono_specMap_of_surjective (Pi.evalRingHom (fun _ : Fin n → Gal(B/A) ↦ B) g)
      (Function.surjective_eval g)
    exact @mono_comp _ _ _ _ _ _ h1 _ inferInstance
  exact (etaleToScheme (SpecK K)).mono_of_mono_map this

omit [FiniteDimensional A B] [IsGalois A B] in

lemma specEval_base (g : Fin n → Gal(B/A)) (x : Spec (CommRingCat.of B)) :
    ((Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n → Gal(B/A) ↦ B) g))) x).asIdeal =
      RingHom.ker (Pi.evalRingHom (fun _ : Fin n → Gal(B/A) ↦ B) g) := by
  have hx : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime x.asIdeal
  change Ideal.comap _ x.asIdeal = _
  rw [hx]
  rfl

lemma sheet_cover (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    ⋃ g, Set.range (sheet K A B n σ g).left = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
  let P : Spec (CommRingCat.of (Rn A B n)) := (nerveIso K A B n σ).hom x
  have := P.isPrime
  obtain ⟨g, hg⟩ := exists_eq_ker_eval (B := B) P.asIdeal
  let pt : Spec (CommRingCat.of B) := ⟨⊥, Ideal.isPrime_bot⟩
  have hP : (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B) g))) pt = P :=
    PrimeSpectrum.ext (by rw [specEval_base, hg])
  refine ⟨g, pt, ?_⟩
  have h2 : (nerveIso K A B n σ).hom ((sheet K A B n σ g).left pt) = (nerveIso K A B n σ).hom x :=
    (scheme_comp_apply _ _ pt).symm.trans
      ((congrArg (fun f ↦ f pt) (sheet_left K A B n σ g)).trans hP)
  exact (scheme_iso_inv_hom_apply _ _).symm.trans
    ((congrArg (nerveIso K A B n σ).inv h2).trans (scheme_iso_inv_hom_apply _ _))

lemma sheet_disjoint (σ : Fin (n + 1) → (galoisFamily K A B).ι) (g h : Fin n → Gal(B/A))
    (hgh : g ≠ h) (Y : (SpecK K).Etale) (a : Y ⟶ etaleObj K B) (b : Y ⟶ etaleObj K B)
    (hab : a ≫ sheet K A B n σ g = b ≫ sheet K A B n σ h) : IsEmpty Y.left := by
  classical
  refine ⟨fun y ↦ ?_⟩
  have h1 := congr_arg (fun f : Y ⟶ Cech.nerve (galoisFamily K A B) σ ↦
    ((f.left ≫ (nerveIso K A B n σ).hom) y).asIdeal) hab
  change ((nerveIso K A B n σ).hom ((sheet K A B n σ g).left (a.left y))).asIdeal =
    ((nerveIso K A B n σ).hom ((sheet K A B n σ h).left (b.left y))).asIdeal at h1
  have key : ∀ (k : Fin n → Gal(B/A)) (z : Spec (CommRingCat.of B)),
      ((nerveIso K A B n σ).hom ((sheet K A B n σ k).left z)).asIdeal =
        RingHom.ker (Pi.evalRingHom (fun _ ↦ B) k) := fun k z ↦
    (congrArg (fun p : Spec (CommRingCat.of (Rn A B n)) ↦ p.asIdeal)
      (scheme_comp_apply _ _ z)).symm.trans
      ((congrArg (fun f ↦ (f z).asIdeal) (sheet_left K A B n σ k)).trans (specEval_base (A := A) (B := B) (n := n) k z))
  rw [key, key] at h1
  have hd : delta (B := B) g ∈ RingHom.ker (Pi.evalRingHom (fun _ ↦ B) h) := by
    simp [delta, Ne.symm hgh]
  rw [← h1] at hd
  simp [delta] at hd

theorem bijective_sheet (σ : Fin (n + 1) → (galoisFamily K A B).ι)
    (H : FiniteFields.Etale.SmallEtaleAbelianSheaf (SpecK K)) :
    Function.Bijective (fun s : ToType (H.obj.obj (op (Cech.nerve (galoisFamily K A B) σ))) ↦
      fun g : ULift.{1} (Fin n → Gal(B/A)) ↦ H.obj.map (sheet K A B n σ g.down).op s) :=
  bijective_restrict_of_disjoint (W := fun _ : ULift.{1} (Fin n → Gal(B/A)) ↦ etaleObj K B)
    (fun g ↦ sheet K A B n σ g.down) (isSheaf_forget H)
    (by
      rw [← sheet_cover K A B n σ]
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.down, hg⟩, fun ⟨g, hg⟩ ↦ ⟨⟨g⟩, hg⟩⟩)
    (fun g ↦ mono_sheet K A B n σ g.down)
    (fun g h hgh Y a b hab ↦ sheet_disjoint K A B n σ g.down h.down
      (fun e ↦ hgh (ULift.ext _ _ e)) Y a b hab)

end Sheets

end WeilConjectures.Etale.GaloisCech


