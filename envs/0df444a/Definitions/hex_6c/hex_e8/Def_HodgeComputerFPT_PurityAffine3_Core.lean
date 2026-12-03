-- Prove2me | Definitions.hex_6c.hex_e8.Def_HodgeComputerFPT_PurityAffine3_Core
-- name    : HodgeComputerFPT_PurityAffine3_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:32:47.369768+00:00
-- url     : https://prove2.me/theorems/6ce8db25-03c5-5d55-982c-d87c04fe98f8
-- title:
--   ## Prop Bundles for Prove2Me Modular Theorem/Solution Slicing -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityAffine3_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityAffine3.lean

import Definitions.hex_e4.hex_da.Def_HodgeComputerFormal_CechDeRham_PurityLocalAPI
import Definitions.hex_98.hex_12.Def_HodgeComputerFormal_CechDeRham_PermRegularToolsAPI
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section CoreDefs

variable {K : Type u} [CommRing K]

def SupportVanishesLocally {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens) (N : ℤ) : Prop :=
  ∀ (O : X.Opens) (_hOaff : IsAffineOpen O)
    (hO : Nonempty (FinAffineCover O.toScheme))
    (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
    Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
      (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n)

abbrev specHom (K : Type u) [CommRing K] (R : Type u) [CommRing R] [Algebra K R] :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K R))

/-- Open complement `Spec R \ V(fs)` of the closed subset cut out by `fs : Fin m → R`. -/
abbrev specOpen {R : Type u} [CommRing R] {m : ℕ} (fs : Fin m → R) :
    (Spec (CommRingCat.of R)).Opens :=
  ⨆ i : Fin m, PrimeSpectrum.basicOpen (R := R) (fs i)

/-- Supported de Rham cohomology of `Spec R` along `V(fs)` vanishes locally below degree `N`. -/
def SpecSupportVanishes (K : Type u) [CommRing K]
    (R : Type u) [CommRing R] [Algebra K R] {m : ℕ} (fs : Fin m → R) (N : ℤ) : Prop :=
  SupportVanishesLocally (specHom K R) (specOpen fs) N

end CoreDefs

section Poly3CoreDefs

abbrev Poly1 (K : Type u) [CommRing K] := Polynomial K

/-- 2-variable iterated polynomials `K[y₀][y₁]`. -/
abbrev Poly2 (K : Type u) [CommRing K] := Polynomial (Polynomial K)

/-- 3-variable iterated polynomials `K[y₀][y₁][y₂]`. -/
abbrev Poly3 (K : Type u) [CommRing K] := Polynomial (Polynomial (Polynomial K))

/-- Coordinate `y₀` in `Poly3 K`. -/
abbrev poly3Y0 (K : Type u) [CommRing K] : Poly3 K := Polynomial.C (Polynomial.C Polynomial.X)

/-- Coordinate `y₁` in `Poly3 K`. -/
abbrev poly3Y1 (K : Type u) [CommRing K] : Poly3 K := Polynomial.C Polynomial.X

/-- Coordinate `y₂` in `Poly3 K`. -/
abbrev poly3Y2 (K : Type u) [CommRing K] : Poly3 K := Polynomial.X

/-- Partial derivative `∂/∂y₀` on `Poly2 K = K[y₀][y₁]`. -/
def poly2Deriv0 {K : Type u} [CommRing K] (p : Poly2 K) : Poly2 K :=
  ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n).derivative

def poly3Deriv0 {K : Type u} [CommRing K] (p : Poly3 K) : Poly3 K :=
  ∑ n ∈ p.support, Polynomial.monomial n (poly2Deriv0 (p.coeff n))

/-- Partial derivative `∂/∂y₁` on `Poly3 K = K[y₀][y₁][y₂]`. -/
def poly3Deriv1 {K : Type u} [CommRing K] (p : Poly3 K) : Poly3 K :=
  ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n).derivative

def mvPoly3ToPoly3 (K : Type u) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] Poly3 K :=
  MvPolynomial.aeval ![poly3Y0 K, poly3Y1 K, poly3Y2 K]

/-- Inverse `K`-algebra hom `Poly3 K →ₐ[K] MvPolynomial (Fin 3) K`. -/
def poly3ToMvPoly3 (K : Type u) [CommRing K] : Poly3 K →ₐ[K] MvPolynomial (Fin 3) K where
  toRingHom := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (MvPolynomial.X 1))
    (MvPolynomial.X 2)
  commutes' c := by
    change Polynomial.eval₂ _ (MvPolynomial.X 2) (Polynomial.C (Polynomial.C (Polynomial.C c))) =
      MvPolynomial.C c
    rw [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

lemma poly3ToMvPoly3_Y0 (K : Type u) [CommRing K] :
    poly3ToMvPoly3 K (poly3Y0 K) = MvPolynomial.X 0 := by
  change Polynomial.eval₂ _ (MvPolynomial.X 2) (Polynomial.C (Polynomial.C Polynomial.X)) =
    MvPolynomial.X 0
  rw [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma poly3ToMvPoly3_Y1 (K : Type u) [CommRing K] :
    poly3ToMvPoly3 K (poly3Y1 K) = MvPolynomial.X 1 := by
  change Polynomial.eval₂ _ (MvPolynomial.X 2) (Polynomial.C Polynomial.X) = MvPolynomial.X 1
  rw [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma poly3ToMvPoly3_Y2 (K : Type u) [CommRing K] :
    poly3ToMvPoly3 K (poly3Y2 K) = MvPolynomial.X 2 := by
  change Polynomial.eval₂ _ (MvPolynomial.X 2) Polynomial.X = MvPolynomial.X 2
  rw [Polynomial.eval₂_X]

lemma mvPoly3ToPoly3_poly3ToMvPoly3_poly1 (K : Type u) [CommRing K] (a : Poly1 K) :
    mvPoly3ToPoly3 K (poly3ToMvPoly3 K (Polynomial.C (Polynomial.C a))) =
      Polynomial.C (Polynomial.C a) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.C_add, Polynomial.C_add, map_add, map_add, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_mul,
      Polynomial.C_pow, Polynomial.C_pow, map_mul, map_mul, map_pow, map_pow]
    have hX0 : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (poly3Y0 K)) = poly3Y0 K := by
      rw [poly3ToMvPoly3_Y0]
      exact MvPolynomial.aeval_X _ 0
    have hC : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (Polynomial.C (Polynomial.C (Polynomial.C c)))) =
        Polynomial.C (Polynomial.C (Polynomial.C c)) := by
      change mvPoly3ToPoly3 K (poly3ToMvPoly3 K (algebraMap K (Poly3 K) c)) =
        algebraMap K (Poly3 K) c
      rw [(poly3ToMvPoly3 K).commutes c, (mvPoly3ToPoly3 K).commutes c]
    rw [hX0, hC]

lemma mvPoly3ToPoly3_poly3ToMvPoly3_poly2 (K : Type u) [CommRing K] (p : Poly2 K) :
    mvPoly3ToPoly3 K (poly3ToMvPoly3 K (Polynomial.C p)) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
      map_mul, map_mul, map_pow, map_pow, mvPoly3ToPoly3_poly3ToMvPoly3_poly1]
    have hX1 : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (poly3Y1 K)) = poly3Y1 K := by
      rw [poly3ToMvPoly3_Y1]
      exact MvPolynomial.aeval_X _ 1
    rw [hX1]

lemma mvPoly3ToPoly3_poly3ToMvPoly3 (K : Type u) [CommRing K] (q : Poly3 K) :
    mvPoly3ToPoly3 K (poly3ToMvPoly3 K q) = q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      mvPoly3ToPoly3_poly3ToMvPoly3_poly2]
    have hX2 : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (poly3Y2 K)) = poly3Y2 K := by
      rw [poly3ToMvPoly3_Y2]
      exact MvPolynomial.aeval_X _ 2
    rw [hX2]

/-- Explicit `K`-algebra equivalence `MvPolynomial (Fin 3) K ≃ₐ[K] Poly3 K` sending
`X 0 ↦ y₀`, `X 1 ↦ y₁`, `X 2 ↦ y₂`. -/
def mvPoly3Equiv (K : Type u) [CommRing K] : MvPolynomial (Fin 3) K ≃ₐ[K] Poly3 K :=
  AlgEquiv.ofAlgHom (mvPoly3ToPoly3 K) (poly3ToMvPoly3 K)
    (AlgHom.ext (mvPoly3ToPoly3_poly3ToMvPoly3 K))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change poly3ToMvPoly3 K (MvPolynomial.aeval ![poly3Y0 K, poly3Y1 K, poly3Y2 K]
        (MvPolynomial.X i)) = MvPolynomial.X i
      rw [MvPolynomial.aeval_X]
      fin_cases i
      · exact poly3ToMvPoly3_Y0 K
      · exact poly3ToMvPoly3_Y1 K
      · exact poly3ToMvPoly3_Y2 K)

lemma mvPoly3Equiv_X0 {K : Type u} [CommRing K] :
    mvPoly3Equiv K (MvPolynomial.X 0) = poly3Y0 K :=
  MvPolynomial.aeval_X _ 0

lemma mvPoly3Equiv_X1 {K : Type u} [CommRing K] :
    mvPoly3Equiv K (MvPolynomial.X 1) = poly3Y1 K :=
  MvPolynomial.aeval_X _ 1

lemma mvPoly3Equiv_X2 {K : Type u} [CommRing K] :
    mvPoly3Equiv K (MvPolynomial.X 2) = poly3Y2 K :=
  MvPolynomial.aeval_X _ 2

end Poly3CoreDefs

section EtalePoly3Base

variable {K : Type u} [CommRing K]

/-- Canonical localization map `A →+* Localization.Away s`, avoiding `Algebra` diamond
elaboration on nested polynomial rings. -/
def awayMap {A : Type u} [CommRing A] (s : A) : A →+* Localization.Away s :=
  algebraMap A (Localization.Away s)

/-- Base-change of a `KaehlerDifferential K R` basis to `Localization.Away a`. -/
def kaehlerBasisLocalizationAway {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    (b : Module.Basis ι R (KaehlerDifferential K R)) (a : R) :
    Module.Basis ι (Localization.Away a) (KaehlerDifferential K (Localization.Away a)) :=
  have _ : Algebra.FormallyEtale R (Localization.Away a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  (b.baseChange (Localization.Away a)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R (Localization.Away a))

lemma kaehlerBasisLocalizationAway_apply {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    (b : Module.Basis ι R (KaehlerDifferential K R)) (a : R) (i : ι) (x : R)
    (hi : b i = KaehlerDifferential.D K R x) :
    kaehlerBasisLocalizationAway b a i =
      KaehlerDifferential.D K (Localization.Away a) (algebraMap R (Localization.Away a) x) := by
  have _ : Algebra.FormallyEtale R (Localization.Away a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  unfold kaehlerBasisLocalizationAway
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, hi]
  have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K R
    (Localization.Away a) x
  exact ((LinearEquiv.symm_apply_eq _).mp h1).symm

/-- If `s` is already a unit in `A`, `IsPermRegular` descends from `Localization.Away s` to `A`. -/
lemma IsPermRegular.of_localization_away_isUnit {A : Type u} [CommRing A] {s : A} (hs : IsUnit s)
    {c : ℕ} {t : Fin c → A}
    (ht : IsPermRegular (Localization.Away s) (awayMap s ∘ t)) :
    IsPermRegular A t := by
  have hH : Submonoid.powers s ≤ IsUnit.submonoid A := by
    rintro _ ⟨k, rfl⟩
    exact hs.pow k
  let e : Localization.Away s ≃ₐ[A] A :=
    (IsLocalization.atUnits A (Submonoid.powers s) (S := Localization.Away s) hH).symm
  have hcomp : e.toRingEquiv ∘ (awayMap s ∘ t) = t := by
    funext i
    exact e.commutes (t i)
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv ht
  rwa [hcomp] at hreg

/-- Data certifying that a `K`-algebra `R` is étale over `Poly3 K = K[y₀][y₁][y₂]`
(preserving permutable regularity on principal opens and admitting `![dy₀, dy₁, dy₂]` as a free
`Ω¹`-basis). -/
structure EtalePoly3Data (K R : Type u) [CommRing K] [CommRing R] [Algebra K R] where
  φ : Poly3 K →ₐ[K] R
  perm_reg : ∀ (s : Poly3 K) {c : ℕ} (t : Fin c → Poly3 K),
    IsPermRegular (Localization.Away s) (fun i => awayMap s (t i)) →
    IsPermRegular (Localization.Away (φ s)) (fun i => awayMap (φ s) (φ (t i)))
  omegaBasis : Module.Basis (Fin 3) R (KaehlerDifferential K R)
  omegaBasis_apply : ∀ i : Fin 3,
    omegaBasis i = KaehlerDifferential.D K R (φ (![poly3Y0 K, poly3Y1 K, poly3Y2 K] i))

/-- Non-dependent `Fin.cons`, preventing dependent-motive metavariables in `SpecSupportVanishes`. -/
abbrev finCons {α : Type*} {m : ℕ} (a : α) (f : Fin m → α) : Fin (m + 1) → α :=
  Fin.cons a f

/-- Non-dependent `Fin.snoc`, preventing dependent-motive metavariables in `SpecSupportVanishes`. -/
abbrev finSnoc {α : Type*} {m : ℕ} (f : Fin m → α) (a : α) : Fin (m + 1) → α :=
  Fin.snoc f a

/-- Permutable regularity passes from `A` to `A[X]` along `Polynomial.C`. -/
lemma IsPermRegular.map_C {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}
    (ht : IsPermRegular A t) : IsPermRegular A[X] (Polynomial.C ∘ t) := by
  intro S i hi y hy
  have hspan : Ideal.span ((Polynomial.C ∘ t) '' (S : Set (Fin c))) =
      Ideal.map Polynomial.C (Ideal.span (t '' (S : Set (Fin c)))) := by
    rw [Ideal.map_span, Set.image_comp]
  rw [hspan, mem_ideal_map_C_iff] at hy ⊢
  intro n
  have hn := hy n
  dsimp only [Function.comp_apply] at hn
  rw [Polynomial.coeff_C_mul] at hn
  exact ht S i hi (y.coeff n) hn

/-- `EtalePoly3Data` is closed under localization at any element `a : R`. -/
def EtalePoly3Data.localization_away {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) (a : R) : EtalePoly3Data K (Localization.Away a) where
  φ := (IsScalarTower.toAlgHom K R (Localization.Away a)).comp E.φ
  perm_reg s c t ht := by
    let R' := Localization.Away a
    let S₁ := Localization.Away (E.φ s)
    let S₁₂ := Localization.Away (algebraMap R S₁ a)
    let S₂₁ := Localization.Away (algebraMap R R' (E.φ s))
    have h1 : IsPermRegular S₁ (algebraMap R S₁ ∘ E.φ ∘ t) := E.perm_reg s t ht
    have h12 : IsPermRegular S₁₂ (algebraMap S₁ S₁₂ ∘ algebraMap R S₁ ∘ E.φ ∘ t) :=
      IsPermRegular.localization (Submonoid.powers (algebraMap R S₁ a)) S₁₂ h1
    have hloc12 : IsLocalization.Away (a * E.φ s) S₁₂ :=
      IsLocalization.Away.mul (S := S₁) S₁₂ (E.φ s) a
    have hloc21' : IsLocalization.Away (E.φ s * a) S₂₁ :=
      IsLocalization.Away.mul (S := R') S₂₁ a (E.φ s)
    have hloc21 : IsLocalization.Away (a * E.φ s) S₂₁ := by
      rwa [mul_comm] at hloc21'
    let e : S₁₂ ≃ₐ[R] S₂₁ := IsLocalization.algEquiv (Submonoid.powers (a * E.φ s)) S₁₂ S₂₁
    have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
    have hcomp : (⇑e.toRingEquiv ∘ algebraMap S₁ S₁₂ ∘ algebraMap R S₁ ∘ ⇑E.φ ∘ t) =
        fun i => awayMap (algebraMap R R' (E.φ s)) (algebraMap R R' (E.φ (t i))) := by
      funext i
      have h1 : algebraMap S₁ S₁₂ (algebraMap R S₁ (E.φ (t i))) = algebraMap R S₁₂ (E.φ (t i)) :=
        (IsScalarTower.algebraMap_apply R S₁ S₁₂ (E.φ (t i))).symm
      have h2 : algebraMap R' S₂₁ (algebraMap R R' (E.φ (t i))) = algebraMap R S₂₁ (E.φ (t i)) :=
        (IsScalarTower.algebraMap_apply R R' S₂₁ (E.φ (t i))).symm
      change e (algebraMap S₁ S₁₂ (algebraMap R S₁ (E.φ (t i)))) =
        algebraMap R' S₂₁ (algebraMap R R' (E.φ (t i)))
      rw [h1, h2]
      exact e.commutes (E.φ (t i))
    rwa [hcomp] at hreg
  omegaBasis := kaehlerBasisLocalizationAway E.omegaBasis a
  omegaBasis_apply i := kaehlerBasisLocalizationAway_apply E.omegaBasis a i _ (E.omegaBasis_apply i)

/-- `EtalePoly3Data` transports along any `K`-algebra equivalence. -/
def EtalePoly3Data.of_algEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (E : EtalePoly3Data K R) (e : R ≃ₐ[K] S) : EtalePoly3Data K S where
  φ := e.toAlgHom.comp E.φ
  perm_reg s c t ht := by
    have h1 := E.perm_reg s t ht
    let _ : Algebra R (Localization.Away (e (E.φ s))) :=
      ((algebraMap S (Localization.Away (e (E.φ s)))).comp e.toRingHom).toAlgebra
    have hloc : IsLocalization.Away (E.φ s) (Localization.Away (e (E.φ s))) := by
      refine IsLocalization.Away.mk _ ?_ (fun z => ?_) (fun x y hxy => ?_)
      · change IsUnit (algebraMap S _ (e (E.φ s)))
        exact IsLocalization.Away.algebraMap_isUnit (e (E.φ s))
      · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (e (E.φ s)) z
        refine ⟨n, e.symm b, ?_⟩
        change z * algebraMap S _ (e (E.φ s)) ^ n = algebraMap S _ (e (e.symm b))
        rw [e.apply_symm_apply]
        exact hb
      · change algebraMap S _ (e x) = algebraMap S _ (e y) at hxy
        obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (e (E.φ s)) hxy
        refine ⟨n, e.injective ?_⟩
        rw [map_mul, map_mul, map_pow]
        exact hn
    let eLoc : Localization.Away (E.φ s) ≃ₐ[R] Localization.Away (e (E.φ s)) :=
      IsLocalization.algEquiv (Submonoid.powers (E.φ s)) _ _
    have hreg := IsPermRegular.ringEquiv eLoc.toRingEquiv h1
    have hcomp : (⇑eLoc.toRingEquiv ∘ fun i => awayMap (E.φ s) (E.φ (t i))) =
        fun i => awayMap (e (E.φ s)) (e (E.φ (t i))) := by
      funext i
      exact eLoc.commutes (E.φ (t i))
    rwa [hcomp] at hreg
  omegaBasis :=
    let _ : Algebra R S := e.toRingHom.toAlgebra
    have _ : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
    let eR : R ≃ₐ[R] S := { toRingEquiv := e.toRingEquiv, commutes' := fun _ => rfl }
    have _ : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv eR
    (E.omegaBasis.baseChange S).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R S)
  omegaBasis_apply i := by
    let _ : Algebra R S := e.toRingHom.toAlgebra
    have _ : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
    let eR : R ≃ₐ[R] S := { toRingEquiv := e.toRingEquiv, commutes' := fun _ => rfl }
    have _ : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv eR
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, E.omegaBasis_apply i]
    have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K R S
      (E.φ (![poly3Y0 K, poly3Y1 K, poly3Y2 K] i))
    exact ((LinearEquiv.symm_apply_eq _).mp h1).symm

/-- If `E.φ s` is already a unit in `R`, `E.perm_reg` gives `IsPermRegular R (E.φ ∘ t)` directly. -/
lemma EtalePoly3Data.perm_reg_of_isUnit {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {s : Poly3 K} (hs : IsUnit (E.φ s)) {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Localization.Away s) (fun i => awayMap s (t i))) :
    IsPermRegular R (E.φ ∘ t) :=
  IsPermRegular.of_localization_away_isUnit hs (E.perm_reg s t ht)

/-- Special case `s = 1`: `IsPermRegular (Poly3 K) t → IsPermRegular R (E.φ ∘ t)`. -/
lemma EtalePoly3Data.perm_reg_one {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {c : ℕ} (t : Fin c → Poly3 K) (ht : IsPermRegular (Poly3 K) t) :
    IsPermRegular R (E.φ ∘ t) :=
  E.perm_reg_of_isUnit (s := 1) (by rw [map_one]; exact isUnit_one) t
    (IsPermRegular.localization (Submonoid.powers (1 : Poly3 K))
      (Localization.Away (1 : Poly3 K)) ht)

end EtalePoly3Base

/-! ### Prop Bundles for Prove2Me Modular Theorem/Solution Slicing -/

structure PurityAffine3LocalEngine1Bundle : Prop where
  SupportVanishesLocally_mono :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N₁ N₂ : ℤ},
      N₁ ≤ N₂ → SupportVanishesLocally sX W N₂ → SupportVanishesLocally sX W N₁
  SupportVanishesLocally_congr :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {W₁ W₂ : X.Opens} {N : ℤ},
      W₁ = W₂ → SupportVanishesLocally sX W₁ N → SupportVanishesLocally sX W₂ N
  SupportVanishesLocally_global :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N : ℤ},
      SupportVanishesLocally sX W N →
      ∀ (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
        (n : ℤ), n < N →
        Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n)
  SupportVanishesLocally_top :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K)) (N : ℤ),
      SupportVanishesLocally sX ⊤ N
  SupportVanishesLocally_of_iso :
    ∀ {K : Type u} [CommRing K] {X₁ X₂ : Scheme.{u}} [X₁.IsSeparated] [X₂.IsSeparated]
      {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
      (e : X₁ ≅ X₂), e.hom ≫ sX₂ = sX₁ → ∀ {W₂ : X₂.Opens} {N : ℤ},
      SupportVanishesLocally sX₂ W₂ N → SupportVanishesLocally sX₁ (e.hom ⁻¹ᵁ W₂) N
  SupportVanishesLocally_of_affine_cover :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens),
      (∀ i, IsAffineOpen (V i)) → (W ⊔ ⨆ i, V i = ⊤) → ∀ {N : ℤ},
      (∀ i, SupportVanishesLocally ((V i).ι ≫ sX) ((V i).ι ⁻¹ᵁ W) N) →
      SupportVanishesLocally sX W N
  SupportVanishesLocally_of_strat :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {W U : X.Opens}, W ≤ U →
      Nonempty (FinAffineCover U.toScheme) → ∀ {N : ℤ},
      SupportVanishesLocally sX U N →
      SupportVanishesLocally (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) N →
      SupportVanishesLocally sX W N

structure PurityAffine3LocalEngine2Bundle : Prop where
  SpecSupportVanishes_mono :
    ∀ {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R]
      {m : ℕ} {fs : Fin m → R} {N₁ N₂ : ℤ},
      N₁ ≤ N₂ → SpecSupportVanishes K R fs N₂ → SpecSupportVanishes K R fs N₁
  SpecSupportVanishes_of_zeroLocus_eq :
    ∀ {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R]
      {m₁ m₂ : ℕ} {fs : Fin m₁ → R} {gs : Fin m₂ → R} {N : ℤ},
      (∀ p : PrimeSpectrum R, (∀ i, fs i ∈ p.asIdeal) ↔ (∀ j, gs j ∈ p.asIdeal)) →
      SpecSupportVanishes K R fs N → SpecSupportVanishes K R gs N
  SpecSupportVanishes_of_one_mem :
    ∀ {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R]
      {m : ℕ} {fs : Fin m → R} {N : ℤ},
      (1 : R) ∈ Ideal.span (Set.range fs) → SpecSupportVanishes K R fs N
  SpecSupportVanishes_algEquiv :
    ∀ {K : Type u} [CommRing K] {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
      [Algebra K R₁] [Algebra K R₂] (e : R₁ ≃ₐ[K] R₂) {m : ℕ} {fs : Fin m → R₁} {N : ℤ},
      SpecSupportVanishes K R₁ fs N → SpecSupportVanishes K R₂ (e ∘ fs) N
  SpecSupportVanishes_of_cover :
    ∀ {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R]
      {m k : ℕ} {fs : Fin m → R} (a : Fin k → R) {N : ℤ},
      (1 : R) ∈ Ideal.span (Set.range fs) ⊔ Ideal.span (Set.range a) →
      (∀ j : Fin k,
        SpecSupportVanishes K (Localization.Away (a j))
          (algebraMap R (Localization.Away (a j)) ∘ fs) N) →
      SpecSupportVanishes K R fs N
  SpecSupportVanishes_of_strat :
    ∀ {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R]
      {m : ℕ} {fs : Fin m → R} (a : R) {N : ℤ},
      SpecSupportVanishes K R (Fin.snoc (α := fun _ => R) fs a) N →
      SpecSupportVanishes K (Localization.Away a)
        (algebraMap R (Localization.Away a) ∘ fs) N →
      SpecSupportVanishes K R fs N
  SpecSupportVanishes_of_permRegular :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      {c r : ℕ} (t : Fin c → R), IsPermRegular R t →
      ∀ (b : Module.Basis (Fin c ⊕ Fin r) R (KaehlerDifferential K R)),
        (∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K R (t j)) →
        SpecSupportVanishes K R t (2 * (c : ℤ))

structure PurityAffine3Alg1Bundle : Prop where
  IsPermRegular_empty :
    ∀ {R : Type u} [CommRing R], IsPermRegular R (Fin.elim0 : Fin 0 → R)
  IsPermRegular_mul_units :
    ∀ {R : Type u} [CommRing R] {c : ℕ} {t : Fin c → R},
      IsPermRegular R t → ∀ (u : Fin c → Rˣ), IsPermRegular R (fun i => (u i : R) * t i)
  IsPermRegular_of_domain_snoc2 :
    ∀ {R : Type u} [CommRing R] [IsDomain R] {a b : R},
      a ≠ 0 → b ≠ 0 →
      (∀ x : R, b * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R)) →
      IsPermRegular R ![a, b]
  IsPermRegular_of_domain_snoc3 :
    ∀ {R : Type u} [CommRing R] [IsDomain R] {a b h : R},
      IsPermRegular R ![a, b] → h ≠ 0 →
      (∀ x : R, h * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R)) →
      (∀ x : R, h * x ∈ Ideal.span ({b} : Set R) → x ∈ Ideal.span ({b} : Set R)) →
      (∀ x : R, h * x ∈ Ideal.span ({a, b} : Set R) → x ∈ Ideal.span ({a, b} : Set R)) →
      IsPermRegular R ![a, b, h]
  natDegree_pos_of_irreducible :
    ∀ {F : Type u} [Field F] {r : F[X]}, Irreducible r → 0 < r.natDegree
  irreducible_isCoprime_derivative :
    ∀ {F : Type u} [Field F] [CharZero F] {r : F[X]},
      Irreducible r → IsCoprime r r.derivative
  exists_sqfreePart :
    ∀ {F : Type u} [Field F] [CharZero F] (p : F[X]), p ≠ 0 →
      ∃ (q : F[X]) (N : ℕ), q.Monic ∧ IsCoprime q q.derivative ∧ q ∣ p ∧ p ∣ q ^ N ∧
        q.natDegree ≤ p.natDegree
  monic_separable_split :
    ∀ {F : Type u} [Field F] {q : F[X]},
      q.Monic → IsCoprime q q.derivative →
      q.natDegree = 0 ∨ Irreducible q ∨
        ∃ q₁ q₂ : F[X], q₁.Monic ∧ q₂.Monic ∧ q = q₁ * q₂ ∧
          q₁.natDegree < q.natDegree ∧ q₂.natDegree < q.natDegree ∧
          IsCoprime q₁ q₂ ∧ IsCoprime q₁ q₁.derivative ∧ IsCoprime q₂ q₂.derivative
  exists_monic_lift_of_surjective :
    ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B),
      Function.Surjective f → ∀ {q : B[X]}, q.Monic → ∃ Q : A[X], Q.Monic ∧ Q.map f = q
  exists_clear_denom_poly :
    ∀ {B : Type u} [CommRing B] [IsDomain B] (p : (FractionRing B)[X]),
      ∃ (c : B) (P : B[X]), c ≠ 0 ∧
        P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p
  exists_clear_denom_poly_monic :
    ∀ {B : Type u} [CommRing B] [IsDomain B] {p : (FractionRing B)[X]},
      p.Monic →
      ∃ (c : B) (P : B[X]), c ≠ 0 ∧ P.leadingCoeff = c ∧ P.natDegree = p.natDegree ∧
        P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p
  isLocalization_polynomial_away :
    ∀ (B : Type u) [CommRing B] (s : B),
      let _ : Algebra B[X] (Localization.Away s)[X] :=
        (Polynomial.mapRingHom (algebraMap B (Localization.Away s))).toAlgebra
      IsLocalization.Away (Polynomial.C s) (Localization.Away s)[X]
  bezout_elim_ufd :
    ∀ {B : Type u} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
      [NormalizationMonoid B] {f g : B[X]}, IsRelPrime f g →
      ∃ (u v : B[X]) (r : B), r ≠ 0 ∧ u * f + v * g = Polynomial.C r

structure PurityAffine3Alg2Bundle : Prop where
  poly2Deriv0_monomial :
    ∀ {K : Type u} [CommRing K] (n : ℕ) (a : Poly1 K),
      poly2Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative
  poly2Deriv0_add :
    ∀ {K : Type u} [CommRing K] (p q : Poly2 K),
      poly2Deriv0 (p + q) = poly2Deriv0 p + poly2Deriv0 q
  poly3Deriv0_monomial :
    ∀ {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K),
      poly3Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n (poly2Deriv0 a)
  poly3Deriv1_monomial :
    ∀ {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K),
      poly3Deriv1 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative
  poly3Deriv0_add :
    ∀ {K : Type u} [CommRing K] (p q : Poly3 K),
      poly3Deriv0 (p + q) = poly3Deriv0 p + poly3Deriv0 q
  poly3Deriv1_add :
    ∀ {K : Type u} [CommRing K] (p q : Poly3 K),
      poly3Deriv1 (p + q) = poly3Deriv1 p + poly3Deriv1 q
  kaehlerD_poly1 :
    ∀ {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
      (φ : Poly3 K →ₐ[K] R) (a : Poly1 K),
      KaehlerDifferential.D K R (φ (Polynomial.C (Polynomial.C a))) =
        φ (Polynomial.C (Polynomial.C a.derivative)) •
          KaehlerDifferential.D K R (φ (poly3Y0 K))
  kaehlerD_poly2 :
    ∀ {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
      (φ : Poly3 K →ₐ[K] R) (p : Poly2 K),
      KaehlerDifferential.D K R (φ (Polynomial.C p)) =
        φ (Polynomial.C (poly2Deriv0 p)) •
          KaehlerDifferential.D K R (φ (poly3Y0 K)) +
        φ (Polynomial.C p.derivative) •
          KaehlerDifferential.D K R (φ (poly3Y1 K))
  kaehlerD_poly3 :
    ∀ {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
      (φ : Poly3 K →ₐ[K] R) (q : Poly3 K),
      KaehlerDifferential.D K R (φ q) =
        φ (poly3Deriv0 q) •
          KaehlerDifferential.D K R (φ (poly3Y0 K)) +
        φ (poly3Deriv1 q) •
          KaehlerDifferential.D K R (φ (poly3Y1 K)) +
        φ q.derivative •
          KaehlerDifferential.D K R (φ (poly3Y2 K))
  charZero_of_ringHom :
    ∀ {F₁ F₂ : Type u} [Field F₁] [CharZero F₁] [Field F₂],
      (F₁ →+* F₂) → CharZero F₂
  exists_lift_same_natDegree_of_surjective :
    ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B),
      Function.Surjective f → ∀ {q : B[X]}, q ≠ 0 →
      ∃ Q : A[X], Q.map f = q ∧ Q.natDegree = q.natDegree ∧ f Q.leadingCoeff = q.leadingCoeff
  poly_ext :
    ∀ {A : Type u} [Semiring A] {p q : A[X]}, (∀ n : ℕ, p.coeff n = q.coeff n) → p = q
  dvd_CC_iff_map_eq_zero_of_ker :
    ∀ {K K₁ : Type u} [CommRing K] [CommRing K₁] {a : Poly1 K}
      (π₁ : Poly1 K →+* K₁), RingHom.ker π₁ = Ideal.span {a} → ∀ (q : Poly3 K),
      Polynomial.C (Polynomial.C a) ∣ q ↔ q.map (Polynomial.mapRingHom π₁) = 0
  map_ne_zero_iff_quotient :
    ∀ {K K₁ : Type u} [CommRing K] [CommRing K₁] {a : Poly1 K}
      (π₁ : Poly1 K →+* K₁), RingHom.ker π₁ = Ideal.span {a} → ∀ (B : Poly2 K),
      B.map π₁ ≠ 0 ↔ B.map (Ideal.Quotient.mk (Ideal.span {a})) ≠ 0
  exists_clear_denom_poly3_level1 :
    ∀ {K K₁ : Type u} [Field K] [Field K₁] {a : Poly1 K}
      (π₁ : Poly1 K →+* K₁), Function.Surjective π₁ → RingHom.ker π₁ = Ideal.span {a} →
      ∀ {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K),
      ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) target ∈
        Ideal.span (Set.range fun i =>
          ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
            (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (hs i)) →
      ∃ (B : Poly2 K) (W : Poly3 K) (U : Fin m → Poly3 K), B.map π₁ ≠ 0 ∧
        Polynomial.C B * target = W * Polynomial.C (Polynomial.C a) + ∑ i : Fin m, U i * hs i
  exists_clear_denom_poly3_poly1 :
    ∀ {K : Type u} [Field K] (h : Polynomial (Polynomial (FractionRing (Poly1 K)))),
      let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
      ∃ (c : Poly1 K) (H : Poly3 K), c ≠ 0 ∧
        H.map (Polynomial.mapRingHom ι₀) = Polynomial.C (Polynomial.C (ι₀ c)) * h
  exists_clear_denom_poly3_mod :
    ∀ {K E₁ : Type u} [Field K] [CommRing E₁]
      {P : Poly2 K} {c₀ : Poly1 K}, c₀ ≠ 0 →
      ∀ {p : Polynomial (FractionRing (Poly1 K))},
      P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
        Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p →
      ∀ (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁), Function.Surjective qP →
      RingHom.ker qP = Ideal.span {p} →
      ∀ {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K),
      target.map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))) ∈
        Ideal.span (Set.range fun i =>
          (hs i).map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K)))))) →
      ∃ (c : Poly1 K) (W : Poly3 K) (U : Fin m → Poly3 K), c ≠ 0 ∧
        Polynomial.C (Polynomial.C c) * target = W * Polynomial.C P + ∑ i : Fin m, U i * hs i

structure PurityAffine3BridgesBundle : Prop where
  permReg_poly3_y0_y1 :
    ∀ {K : Type u} [Field K] {a₀ : Poly1 K}, a₀ ≠ 0 → ∀ {b₀ : Poly2 K}, b₀.Monic →
      IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀]
  permReg_poly3_y0_y1_y2 :
    ∀ {K : Type u} [Field K] {a₀ : Poly1 K}, a₀ ≠ 0 → ∀ {b₀ : Poly2 K}, b₀.Monic →
      ∀ {H₃ : Poly3 K}, H₃.Monic →
      IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃]
  permReg_poly3_poly2_poly3 :
    ∀ {K : Type u} [Field K] {p : Poly2 K}, p ≠ 0 → ∀ {Q : Poly3 K} {B : Poly2 K},
      B ≠ 0 → Q.leadingCoeff = B →
      IsPermRegular (Localization.Away (Polynomial.C B))
        (fun i => awayMap (Polynomial.C B) (![Polynomial.C p, Q] i))
  EtalePoly3Data_vanish_y0_y1 :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {a₀ : Poly1 K}, a₀ ≠ 0 → ∀ {b₀ : Poly2 K}, b₀.Monic →
      IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))) →
      IsUnit (E.φ (Polynomial.C b₀.derivative)) →
      SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀)] 4
  EtalePoly3Data_vanish_y0_y2 :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {a₀ : Poly1 K}, a₀ ≠ 0 → ∀ {P : Poly3 K} {B : Poly2 K},
      B ≠ 0 → P.leadingCoeff = B → IsUnit (E.φ (Polynomial.C B)) →
      IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))) →
      IsUnit (E.φ P.derivative) →
      SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ P] 4
  EtalePoly3Data_vanish_y1_y2 :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {P₁ : Poly2 K}, P₁ ≠ 0 → ∀ {Q₁ : Poly3 K} {B : Poly2 K},
      B ≠ 0 → Q₁.leadingCoeff = B → IsUnit (E.φ (Polynomial.C B)) →
      IsUnit (E.φ (Polynomial.C P₁.derivative)) → IsUnit (E.φ Q₁.derivative) →
      SpecSupportVanishes K R ![E.φ (Polynomial.C P₁), E.φ Q₁] 4
  EtalePoly3Data_vanish_y0_y1_y2 :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {a₀ : Poly1 K}, a₀ ≠ 0 → ∀ {b₀ : Poly2 K}, b₀.Monic →
      ∀ {H₃ : Poly3 K}, H₃.Monic →
      IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))) →
      IsUnit (E.φ (Polynomial.C b₀.derivative)) →
      IsUnit (E.φ H₃.derivative) →
      SpecSupportVanishes K R
        ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀), E.φ H₃] 4
  one_mem_sup_span_mul :
    ∀ {R : Type u} [CommRing R] (I : Ideal R) {x y : R},
      (1 : R) ∈ I ⊔ Ideal.span {x} → (1 : R) ∈ I ⊔ Ideal.span {y} →
      (1 : R) ∈ I ⊔ Ideal.span {x * y}

structure PurityAffine3Level0Bundle : Prop where
  specSupportVanishes_etale3_level0 :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {a₀ : Poly1 K}, a₀.Monic → Irreducible a₀ →
      ∀ {b₀ : Poly2 K}, b₀.map (Ideal.Quotient.mk (Ideal.span {a₀})) ≠ 0 →
      ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) 4

structure PurityAffine3Level1Bundle : Prop where
  specSupportVanishes_etale3_level1 :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {a₀ : Poly1 K}, a₀ ≠ 0 → ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      (∀ r : Poly1 K, Irreducible r → r ∣ a₀ →
        ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i)) →
      SpecSupportVanishes K R
        (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) 4

structure PurityAffine3Level2aBundle : Prop where
  isRelPrime_not_dvd_CC :
    ∀ {K : Type u} [Field K] {f g : Poly3 K}, IsRelPrime f g →
      ∀ (r : Poly1 K), Irreducible r →
        ¬(Polynomial.C (Polynomial.C r) ∣ f ∧ Polynomial.C (Polynomial.C r) ∣ g)
  level2_strat_closed :
    ∀ {K : Type u} [Field K] [CharZero K] {f g : Poly3 K}, IsRelPrime f g →
      ∀ {S : Type u} [CommRing S] [Algebra K S] (ES : EtalePoly3Data K S)
        (P : Poly2 K) (c : Poly1 K), c ≠ 0 →
        SpecSupportVanishes K S
          (finSnoc ![ES.φ (Polynomial.C P), ES.φ f, ES.φ g]
            (ES.φ (Polynomial.C (Polynomial.C c)))) 4
  specSupportVanishes_etale3_level2_irred :
    ∀ {K : Type u} [Field K] [CharZero K] {E₁ : Type u} [Field E₁] [CharZero E₁]
      {f g : Poly3 K}, IsRelPrime f g →
      ∀ {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
        (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K),
        Irreducible p → IsCoprime p p.derivative →
        c₀ ≠ 0 → P.leadingCoeff = c₀ →
        P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
          Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p →
        ∀ (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁), Function.Surjective qP →
        RingHom.ker qP = Ideal.span {p} →
        SpecSupportVanishes K R ![E.φ (Polynomial.C P), E.φ f, E.φ g] 4

structure PurityAffine3Level2Bundle : Prop where
  specSupportVanishes_etale3 :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {f g : Poly3 K}, IsRelPrime f g →
      SpecSupportVanishes K R ![E.φ f, E.φ g] 4
  specSupportVanishes_etale3_mv :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      (E : EtalePoly3Data K R) {f g : MvPolynomial (Fin 3) K}, IsRelPrime f g →
      SpecSupportVanishes K R ![E.φ (mvPoly3Equiv K f), E.φ (mvPoly3Equiv K g)] 4

end FptCech


