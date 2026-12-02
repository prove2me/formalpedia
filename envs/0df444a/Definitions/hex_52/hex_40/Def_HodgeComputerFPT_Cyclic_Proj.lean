-- Prove2me | Definitions.hex_52.hex_40.Def_HodgeComputerFPT_Cyclic_Proj
-- name    : HodgeComputerFPT_Cyclic_Proj
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:07:59.510823+00:00
-- url     : https://prove2.me/theorems/52405fd9-2801-53c7-b375-71c2a93fb9c7
-- title:
--   HodgeComputer definitions: Cyclic Proj
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_Proj` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_28.hex_d7.Def_HodgeComputerFPT_Cyclic_AlgebraAPI
import Definitions.hex_66.hex_4b.Def_HodgeComputerFormal_CechDeRham_Complex
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

section ProjBridgeDefs

/-- Diamond-free wrapper around `HomogeneousLocalization.Away 𝒜 f` equipped with the `R`-algebra
structure induced by `e₀ : R ≃+* 𝒜 0`. -/
def ProjSecAway {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (_e₀ : R ≃+* 𝒜 0) (f : A) : Type u :=
  HomogeneousLocalization.Away 𝒜 f

instance ProjSecAway.commRing {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    CommRing (ProjSecAway e₀ f) :=
  inferInstanceAs (CommRing (HomogeneousLocalization.Away 𝒜 f))

instance ProjSecAway.algebra {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    Algebra R (ProjSecAway e₀ f) :=
  ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp e₀.toRingHom).toAlgebra

/-- Typed constructor into `ProjSecAway e₀ f` (preserves `ProjSecAway` at implicit transparency). -/
def ProjSecAway.mk {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) : ProjSecAway e₀ f :=
  HomogeneousLocalization.Away.mk 𝒜 hf n a ha

/-- Ring hom `ProjSecAway e₀ f →+* Localization.Away f` via `HomogeneousLocalization.val`. -/
def ProjSecAway.valHom {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    ProjSecAway e₀ f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

lemma ProjSecAway.val_one {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    HomogeneousLocalization.val (1 : ProjSecAway e₀ f) = 1 :=
  map_one (ProjSecAway.valHom e₀ f)

lemma ProjSecAway.val_zero {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    HomogeneousLocalization.val (0 : ProjSecAway e₀ f) = 0 :=
  map_zero (ProjSecAway.valHom e₀ f)

lemma ProjSecAway.val_add {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x y : ProjSecAway e₀ f) :
    HomogeneousLocalization.val (x + y) =
      HomogeneousLocalization.val x + HomogeneousLocalization.val y :=
  map_add (ProjSecAway.valHom e₀ f) x y

lemma ProjSecAway.val_mul {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x y : ProjSecAway e₀ f) :
    HomogeneousLocalization.val (x * y) =
      HomogeneousLocalization.val x * HomogeneousLocalization.val y :=
  map_mul (ProjSecAway.valHom e₀ f) x y

lemma ProjSecAway.val_neg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x : ProjSecAway e₀ f) :
    HomogeneousLocalization.val (-x) = -HomogeneousLocalization.val x :=
  map_neg (ProjSecAway.valHom e₀ f) x

lemma ProjSecAway.val_pow {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x : ProjSecAway e₀ f) (n : ℕ) :
    HomogeneousLocalization.val (x ^ n) = HomogeneousLocalization.val x ^ n :=
  map_pow (ProjSecAway.valHom e₀ f) x n

lemma ProjSecAway.val_sum {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) {ι : Type*} (s : Finset ι)
    (g : ι → ProjSecAway e₀ f) :
    HomogeneousLocalization.val (∑ i ∈ s, g i) =
      ∑ i ∈ s, HomogeneousLocalization.val (g i) :=
  map_sum (ProjSecAway.valHom e₀ f) g s

lemma ProjSecAway.val_prod {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) {ι : Type*} (s : Finset ι)
    (g : ι → ProjSecAway e₀ f) :
    HomogeneousLocalization.val (∏ i ∈ s, g i) =
      ∏ i ∈ s, HomogeneousLocalization.val (g i) :=
  map_prod (ProjSecAway.valHom e₀ f) g s

/-- Structure morphism `sProj e₀ : Proj 𝒜 ⟶ Spec R` induced by `e₀ : R ≃+* 𝒜 0`. -/
def sProj {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) :
    Proj 𝒜 ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e₀.toRingHom)

/-- `R`-algebra localization map `ProjSecAway e₀ f →ₐ[R] ProjSecAway e₀ x` for `x = f * g`. -/
def projAwayMapAlg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m' : ℕ} {f g x : A} (hg : g ∈ 𝒜 m') (hx : x = f * g) :
    ProjSecAway e₀ f →ₐ[R] ProjSecAway e₀ x where
  toRingHom := HomogeneousLocalization.awayMap 𝒜 hg hx
  commutes' r := HomogeneousLocalization.awayMap_fromZeroRingHom 𝒜 hg hx (e₀ r)

lemma val_projAwayMapAlg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m m' : ℕ} {f g x : A} (hf : f ∈ 𝒜 m) (hg : g ∈ 𝒜 m') (hx : x = f * g)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • m)) :
    HomogeneousLocalization.val
        (projAwayMapAlg e₀ hg hx (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
      Localization.mk (a * g ^ n) (⟨x ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers x) := by
  change (HomogeneousLocalization.awayMap 𝒜 hg hx
      (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)).val = _
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]

/-- `R`-algebra map induced by a graded ring hom `φ : 𝒜 →+*ᵍ ℬ` commuting with `e₀`. -/
def projAwayMapGraded {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type*} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    (f : A) :
    ProjSecAway e₀A f →ₐ[R] ProjSecAway e₀B (φ f) where
  toRingHom := HomogeneousLocalization.Away.map φ f
  commutes' r := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.map φ (Submonoid.powers_le.mpr (Submonoid.mem_powers (φ f)))
        (HomogeneousLocalization.mk ⟨0, e₀A r, 1, Submonoid.one_mem _⟩)).val =
      (HomogeneousLocalization.mk ⟨0, e₀B r, 1, Submonoid.one_mem _⟩).val
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact hφe r
    · ext; exact map_one φ

lemma val_projAwayMapGraded {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type*} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • m)) :
    HomogeneousLocalization.val
        (projAwayMapGraded e₀A e₀B φ hφe f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
      Localization.mk (φ a) (⟨φ f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (φ f)) := by
  change (HomogeneousLocalization.Away.map φ f
      (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)).val = _
  rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]

def awayEquivOfEq {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst h; exact RingEquiv.refl _

end ProjBridgeDefs

section ProjectiveSpaceP3

variable (R : Type u) [CommRing R]

/-- Standard homogeneous grading on `R[x₀, x₁, x₂, x₃]`. -/
abbrev P3Grad := MvPolynomial.homogeneousSubmodule (Fin 4) R

/-- Canonical `GradedRing` instance on `P3Grad R`. -/
instance p3GradedRing (R : Type u) [CommRing R] : GradedRing (P3Grad R) :=
  MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)

lemma mem_P3Grad_X (i : Fin 4) : MvPolynomial.X i ∈ P3Grad R 1 :=
  MvPolynomial.isHomogeneous_X R i

lemma mem_P3Grad_of_isHomog {d : ℕ} {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) :
    p ∈ P3Grad R d := hp

/-- Projective 3-space `ℙ³_R = Proj R[x₀, x₁, x₂, x₃]`. -/
abbrev P3 : Scheme.{u} := Proj (P3Grad R)

/-- Canonical ring isomorphism `R ≃+* (P3Grad R 0)`. -/
def p3ZeroEquiv : R ≃+* P3Grad R 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 4) c⟩
  invFun x := x.1.coeff 0
  left_inv c := by simp [MvPolynomial.coeff_C]
  right_inv x := by
    apply Subtype.ext
    ext m
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.coeff_C]
    · change (MvPolynomial.C (x.1.coeff 0)).coeff m = x.1.coeff m
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      symm
      by_contra hne
      have hdeg := x.2 hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
      exact hm (Finsupp.ext fun i =>
        if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
  map_mul' c d := Subtype.ext (map_mul MvPolynomial.C c d)
  map_add' c d := Subtype.ext (map_add MvPolynomial.C c d)

/-- Structure morphism `sP3 R : ℙ³_R ⟶ Spec R`. -/
def sP3 : P3 R ⟶ Spec (CommRingCat.of R) :=
  sProj (p3ZeroEquiv R)

instance : (P3 R).IsSeparated := inferInstance

/-- Standard coordinate affine open `D_+(x_i) ⊂ ℙ³_R`. -/
def p3Open (i : Fin 4) : (P3 R).Opens :=
  Proj.basicOpen (P3Grad R) (MvPolynomial.X i)

lemma isAffineOpen_p3Open (i : Fin 4) : IsAffineOpen (p3Open R i) :=
  Proj.isAffineOpen_basicOpen (P3Grad R) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one

lemma iSup_p3Open_eq_top : ⨆ i : Fin 4, p3Open R i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' (P3Grad R) (fun i : Fin 4 => MvPolynomial.X i)
    (fun i => ⟨1, MvPolynomial.isHomogeneous_X R i⟩) ?_
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.C c = algebraMap (P3Grad R 0) (MvPolynomial (Fin 4) R) (p3ZeroEquiv R c) := rfl
    rw [hC]; exact Subalgebra.algebraMap_mem _ _
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u i hu => exact mul_mem (hu trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Standard 4-open affine cover `{D_+(x_i)}` of `ℙ³_R`. -/
def p3StdCover : FinAffineCover (P3 R) where
  m := 4
  open_ := p3Open R
  isAffine := isAffineOpen_p3Open R
  covers := iSup_p3Open_eq_top R

/-- Principal basic open `D_+(F) ⊂ ℙ³_R` for any `F ∈ R[x₀, x₁, x₂, x₃]`. -/
def p3OpenH (F : MvPolynomial (Fin 4) R) : (P3 R).Opens :=
  Proj.basicOpen (P3Grad R) F

lemma isAffineOpen_p3OpenH {d : ℕ} (hd : 0 < d) {F : MvPolynomial (Fin 4) R}
    (hF : F.IsHomogeneous d) : IsAffineOpen (p3OpenH R F) :=
  Proj.isAffineOpen_basicOpen (P3Grad R) F hF hd

/-- Involution `σ : (x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, -x₃)` on `R[x₀, x₁, x₂, x₃]`. -/
def sigmaP3Poly : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
    (MvPolynomial.aeval fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg])
    (by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg])

/-- Dehomogenization of `R[x₀, x₁, x₂, x₃]` on the affine chart `x_i = 1` into `R[t₀, t₁, t₂]`,
sending `x_i ↦ 1` and `x_{i.succAbove k} ↦ t_k`. -/
def chartVar (i j : Fin 4) : MvPolynomial (Fin 3) R :=
  if h : j = i then 1
  else MvPolynomial.X (if hlt : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩)

lemma chartVar_self (i : Fin 4) : chartVar R i i = 1 := by simp [chartVar]

lemma chartVar_succAbove (i : Fin 4) (k : Fin 3) :
    chartVar R i (i.succAbove k) = MvPolynomial.X k := by
  have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
  simp only [chartVar, hne, ↓reduceDIte]
  congr 1; ext
  by_cases h : k.castSucc < i
  · have h1 : (i.succAbove k).1 = k.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
    have hlt : (i.succAbove k).1 < i.1 := by rw [h1]; exact h
    rw [dif_pos hlt]; exact h1
  · have hle : i ≤ k.castSucc := not_lt.mp h
    have h1 : (i.succAbove k).1 = k.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have hlt : ¬ (i.succAbove k).1 < i.1 := by rw [h1]; exact not_lt.mpr (by have : i.1 ≤ k.1 := hle; omega)
    rw [dif_neg hlt]; change (i.succAbove k).1 - 1 = k.1; omega

/-- Dehomogenization `R`-algebra hom `R[x₀, x₁, x₂, x₃] →ₐ[R] R[t₀, t₁, t₂]` at `x_i = 1`. -/
def dehomogPoly (i : Fin 4) : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (chartVar R i)

lemma dehomogPoly_X_self (i : Fin 4) : dehomogPoly R i (MvPolynomial.X i) = 1 := by
  simp [dehomogPoly, chartVar_self]

lemma dehomogPoly_X_succAbove (i : Fin 4) (k : Fin 3) :
    dehomogPoly R i (MvPolynomial.X (i.succAbove k)) = MvPolynomial.X k := by
  simp [dehomogPoly, chartVar_succAbove]

/-- Forward map of `p3AwayEquivPoly`: dehomogenization at `x_i = 1`. -/
def p3AwayEquivPolyFwd (i : Fin 4) :
    ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) →ₐ[R] MvPolynomial (Fin 3) R :=
  let locToPoly : Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 4) R) →+* MvPolynomial (Fin 3) R :=
    IsLocalization.Away.lift (MvPolynomial.X i)
      (by rw [show (dehomogPoly R i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self R i]; exact isUnit_one)
  { toRingHom := locToPoly.comp (ProjSecAway.valHom (p3ZeroEquiv R) (MvPolynomial.X i)),
    commutes' := fun c => by
      change locToPoly (algebraMap (MvPolynomial (Fin 4) R) _ (MvPolynomial.C c)) = MvPolynomial.C c
      rw [IsLocalization.Away.lift_eq]
      exact (dehomogPoly R i).commutes c }

/-- Backward map of `p3AwayEquivPoly`: `t_k ↦ x_{i.succAbove k} / x_i`. -/
def p3AwayEquivPolyBwd (i : Fin 4) :
    MvPolynomial (Fin 3) R →ₐ[R] ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) :=
  MvPolynomial.aeval fun k : Fin 3 =>
    ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) 1
      (MvPolynomial.X (i.succAbove k)) (by simpa using mem_P3Grad_X R (i.succAbove k))

end ProjectiveSpaceP3

section CyclicGradingDefs

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K)

/-- Weighted homogeneous grading on `CubicExt H = K[x₀, x₁, x₂, x₃, u] / (u³ + H)`
with `deg x_i = 1`, `deg u = 2`. -/
def cyclicGrading (d : ℕ) : AddSubgroup (CubicExt (A := MvPolynomial (Fin 4) K) H) where
  carrier := { x |
    x.p0.IsHomogeneous d ∧
    (if 2 ≤ d then x.p1.IsHomogeneous (d - 2) else x.p1 = 0) ∧
    (if 4 ≤ d then x.p2.IsHomogeneous (d - 4) else x.p2 = 0) }
  zero_mem' := by
    refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
  add_mem' {x y} hx hy := by
    refine ⟨hx.1.add hy.1, ?_, ?_⟩
    · have h1x := hx.2.1; have h1y := hy.2.1
      split_ifs at h1x h1y ⊢
      · exact h1x.add h1y
      · change x.p1 + y.p1 = 0; rw [h1x, h1y, add_zero]
    · have h2x := hx.2.2; have h2y := hy.2.2
      split_ifs at h2x h2y ⊢
      · exact h2x.add h2y
      · change x.p2 + y.p2 = 0; rw [h2x, h2y, add_zero]
  neg_mem' {x} hx := by
    refine ⟨hx.1.neg, ?_, ?_⟩
    · have h1x := hx.2.1
      split_ifs at h1x ⊢
      · exact h1x.neg
      · change -x.p1 = 0; rw [h1x, neg_zero]
    · have h2x := hx.2.2
      split_ifs at h2x ⊢
      · exact h2x.neg
      · change -x.p2 = 0; rw [h2x, neg_zero]

/-- Degree-`d` homogeneous component of an element of `CubicExt H`. -/
def cyclicGradedComp (x : CubicExt (A := MvPolynomial (Fin 4) K) H) (d : ℕ) : cyclicGrading K H d :=
  ⟨⟨MvPolynomial.homogeneousComponent d x.p0,
    if 2 ≤ d then MvPolynomial.homogeneousComponent (d - 2) x.p1 else 0,
    if 4 ≤ d then MvPolynomial.homogeneousComponent (d - 4) x.p2 else 0⟩,
   ⟨MvPolynomial.homogeneousComponent_isHomogeneous d x.p0,
    by by_cases h2 : 2 ≤ d <;> simp only [h2, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ x.p1,
    by by_cases h4 : 4 ≤ d <;> simp only [h4, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ x.p2⟩⟩

/-- Direct-sum decomposition map for `cyclicGrading K H`. -/
def cyclicGradedDecomp (x : CubicExt (A := MvPolynomial (Fin 4) K) H) :
    DirectSum ℕ (fun d => cyclicGrading K H d) :=
  DirectSum.mk (fun d => cyclicGrading K H d)
    (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
    (fun d => cyclicGradedComp K H x d.1)

end CyclicGradingDefs

/-- Bundled Proj-bridge, `ℙ³`, dehomogenization, and `cyclicGradedRing` theorems. -/
structure CyclicProjProp : Prop where
  irrelevant_le_map_of_graded_bij :
    ∀ {A : Type u} [CommRing A]
      {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
      {𝒜 : ℕ → σ} [GradedRing 𝒜]
      (φ : 𝒜 →+*ᵍ 𝒜), Function.Bijective φ →
      HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ
  fromZeroRingHom_comp_awayToSection :
    ∀ {A : Type u} [CommRing A] {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
      {𝒜 : ℕ → σ} [GradedRing 𝒜] {m : ℕ} {f : A} (_hf : f ∈ 𝒜 m) (_hm : 0 < m),
      CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
          Proj.awayToSection 𝒜 f =
        (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
          (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _)
  sigmaP3Poly_monomial :
    ∀ (R : Type u) [CommRing R] (m : Fin 4 →₀ ℕ) (c : R),
      sigmaP3Poly R (MvPolynomial.monomial m c) =
        MvPolynomial.monomial m (((-1 : R) ^ (m 2 + m 3)) * c)
  sigmaP3Poly_isHomogeneous :
    ∀ (R : Type u) [CommRing R] {n : ℕ} {p : MvPolynomial (Fin 4) R},
      p.IsHomogeneous n → (sigmaP3Poly R p).IsHomogeneous n
  pderiv_dehomogPoly :
    ∀ (R : Type u) [CommRing R] (i : Fin 4) (k : Fin 3) (P : MvPolynomial (Fin 4) R),
      MvPolynomial.pderiv k (dehomogPoly R i P) =
        dehomogPoly R i (MvPolynomial.pderiv (i.succAbove k) P)
  p3AwayEquivPoly_right_inv :
    ∀ (R : Type u) [CommRing R] (i : Fin 4),
      (p3AwayEquivPolyFwd R i).comp (p3AwayEquivPolyBwd R i) = AlgHom.id R _
  p3AwayEquivPoly_left_inv :
    ∀ (R : Type u) [CommRing R] (i : Fin 4),
      (p3AwayEquivPolyBwd R i).comp (p3AwayEquivPolyFwd R i) = AlgHom.id R _
  cyclicGradedMonoid :
    ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K),
      H.IsHomogeneous 6 → SetLike.GradedMonoid (cyclicGrading K H)
  cyclicGradedDecomp_left_inv :
    ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K) (_hH : H.IsHomogeneous 6)
      (x : CubicExt (A := MvPolynomial (Fin 4) K) H),
      DirectSum.coeAddMonoidHom (cyclicGrading K H) (cyclicGradedDecomp K H x) = x
  cyclicGradedDecomp_right_inv :
    ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K) (_hH : H.IsHomogeneous 6)
      (g : DirectSum ℕ (fun d => cyclicGrading K H d)),
      cyclicGradedDecomp K H (DirectSum.coeAddMonoidHom (cyclicGrading K H) g) = g

end FptCyclicHomotopy


