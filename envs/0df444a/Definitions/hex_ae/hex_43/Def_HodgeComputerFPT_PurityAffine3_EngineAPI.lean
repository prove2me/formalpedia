-- Prove2me | Definitions.hex_ae.hex_43.Def_HodgeComputerFPT_PurityAffine3_EngineAPI
-- name    : HodgeComputerFPT_PurityAffine3_EngineAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:35:45.403055+00:00
-- url     : https://prove2.me/theorems/ae4300ef-fb62-5048-a641-0ef480e1a94f
-- title:
--   HodgeComputer definitions: PurityAffine3 EngineAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityAffine3_EngineAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityAffine3.lean

import Definitions.hex_6c.hex_e8.Def_HodgeComputerFPT_PurityAffine3_Core
import Theorems.hex_ba.hex_52.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_localEngine1
import Theorems.hex_99.hex_e4.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_localEngine2
import Theorems.hex_bf.hex_32.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_alg1
import Theorems.hex_a5.hex_bc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_alg2

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

lemma SupportVanishesLocally.mono {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N₁ N₂ : ℤ}
    (hN : N₁ ≤ N₂) (h : SupportVanishesLocally sX W N₂) :
    SupportVanishesLocally sX W N₁ :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_mono hN h

lemma SupportVanishesLocally.congr {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W₁ W₂ : X.Opens} {N : ℤ}
    (hW : W₁ = W₂) (h : SupportVanishesLocally sX W₁ N) :
    SupportVanishesLocally sX W₂ N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_congr hW h

theorem SupportVanishesLocally.global {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N : ℤ}
    (h : SupportVanishesLocally sX W N)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_global h hX hW n hn

lemma SupportVanishesLocally.top {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (N : ℤ) :
    SupportVanishesLocally sX ⊤ N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_top sX N

theorem SupportVanishesLocally.of_iso {K : Type u} [CommRing K] {X₁ X₂ : Scheme.{u}}
    [X₁.IsSeparated] [X₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    (e : X₁ ≅ X₂) (he : e.hom ≫ sX₂ = sX₁) {W₂ : X₂.Opens} {N : ℤ}
    (h : SupportVanishesLocally sX₂ W₂ N) :
    SupportVanishesLocally sX₁ (e.hom ⁻¹ᵁ W₂) N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_of_iso e he h

theorem SupportVanishesLocally.of_affine_cover {K : Type u} [CommRing K] {X : Scheme.{u}}
    [X.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {m : ℕ}
    (V : Fin m → X.Opens) (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
    {N : ℤ} (hloc : ∀ i, SupportVanishesLocally ((V i).ι ≫ sX) ((V i).ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_of_affine_cover V hVaff hcov hloc

theorem SupportVanishesLocally.of_strat {K : Type u} [CommRing K] {X : Scheme.{u}}
    [X.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)} {W U : X.Opens} (hWU : W ≤ U)
    (hUcov : Nonempty (FinAffineCover U.toScheme)) {N : ℤ}
    (hXU : SupportVanishesLocally sX U N)
    (hUW : SupportVanishesLocally (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_of_strat hWU hUcov hXU hUW

lemma SpecSupportVanishes.mono {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} {fs : Fin m → R} {N₁ N₂ : ℤ} (hN : N₁ ≤ N₂)
    (h : SpecSupportVanishes K R fs N₂) : SpecSupportVanishes K R fs N₁ :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2.{u}).SpecSupportVanishes_mono hN h

lemma SpecSupportVanishes.of_zeroLocus_eq {K : Type u} [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] {m₁ m₂ : ℕ} {fs : Fin m₁ → R} {gs : Fin m₂ → R} {N : ℤ}
    (heq : ∀ p : PrimeSpectrum R, (∀ i, fs i ∈ p.asIdeal) ↔ (∀ j, gs j ∈ p.asIdeal))
    (h : SpecSupportVanishes K R fs N) : SpecSupportVanishes K R gs N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2.{u}).SpecSupportVanishes_of_zeroLocus_eq heq h

lemma SpecSupportVanishes.of_one_mem {K : Type u} [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] {m : ℕ} {fs : Fin m → R} {N : ℤ}
    (h1 : (1 : R) ∈ Ideal.span (Set.range fs)) : SpecSupportVanishes K R fs N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2.{u}).SpecSupportVanishes_of_one_mem h1

theorem SpecSupportVanishes.algEquiv {K : Type u} [CommRing K] {R₁ R₂ : Type u}
    [CommRing R₁] [CommRing R₂] [Algebra K R₁] [Algebra K R₂] (e : R₁ ≃ₐ[K] R₂)
    {m : ℕ} {fs : Fin m → R₁} {N : ℤ} (h : SpecSupportVanishes K R₁ fs N) :
    SpecSupportVanishes K R₂ (e ∘ fs) N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2.{u}).SpecSupportVanishes_algEquiv e h

theorem SpecSupportVanishes.of_cover {K : Type u} [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] {m k : ℕ} {fs : Fin m → R} (a : Fin k → R) {N : ℤ}
    (hcov : (1 : R) ∈ Ideal.span (Set.range fs) ⊔ Ideal.span (Set.range a))
    (hloc : ∀ j : Fin k,
      SpecSupportVanishes K (Localization.Away (a j))
        (algebraMap R (Localization.Away (a j)) ∘ fs) N) :
    SpecSupportVanishes K R fs N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2.{u}).SpecSupportVanishes_of_cover a hcov hloc

theorem SpecSupportVanishes.of_strat {K : Type u} [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] {m : ℕ} {fs : Fin m → R} (a : R) {N : ℤ}
    (hclosed : SpecSupportVanishes K R (Fin.snoc (α := fun _ => R) fs a) N)
    (hopen : SpecSupportVanishes K (Localization.Away a)
      (algebraMap R (Localization.Away a) ∘ fs) N) :
    SpecSupportVanishes K R fs N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2.{u}).SpecSupportVanishes_of_strat a hclosed hopen

theorem SpecSupportVanishes.of_permRegular {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R] {c r : ℕ} (t : Fin c → R)
    (hreg : IsPermRegular R t)
    (b : Module.Basis (Fin c ⊕ Fin r) R (KaehlerDifferential K R))
    (hb : ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K R (t j)) :
    SpecSupportVanishes K R t (2 * (c : ℤ)) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2.{u}).SpecSupportVanishes_of_permRegular t hreg b hb

lemma IsPermRegular.empty {R : Type u} [CommRing R] :
    IsPermRegular R (Fin.elim0 : Fin 0 → R) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).IsPermRegular_empty

lemma IsPermRegular.mul_units {R : Type u} [CommRing R] {c : ℕ} {t : Fin c → R}
    (ht : IsPermRegular R t) (u : Fin c → Rˣ) :
    IsPermRegular R (fun i => (u i : R) * t i) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).IsPermRegular_mul_units ht u

theorem IsPermRegular.of_domain_snoc2 {R : Type u} [CommRing R] [IsDomain R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : ∀ x : R, b * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R)) :
    IsPermRegular R ![a, b] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).IsPermRegular_of_domain_snoc2 ha hb hba

theorem IsPermRegular.of_domain_snoc3 {R : Type u} [CommRing R] [IsDomain R] {a b h : R}
    (hab : IsPermRegular R ![a, b]) (hh : h ≠ 0)
    (hha : ∀ x : R, h * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R))
    (hhb : ∀ x : R, h * x ∈ Ideal.span ({b} : Set R) → x ∈ Ideal.span ({b} : Set R))
    (hhab : ∀ x : R, h * x ∈ Ideal.span ({a, b} : Set R) → x ∈ Ideal.span ({a, b} : Set R)) :
    IsPermRegular R ![a, b, h] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).IsPermRegular_of_domain_snoc3 hab hh hha hhb hhab

lemma natDegree_pos_of_irreducible {F : Type u} [Field F] {r : F[X]} (hr : Irreducible r) :
    0 < r.natDegree :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).natDegree_pos_of_irreducible hr

lemma irreducible_isCoprime_derivative {F : Type u} [Field F] [CharZero F] {r : F[X]}
    (hr : Irreducible r) : IsCoprime r r.derivative :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).irreducible_isCoprime_derivative hr

theorem exists_sqfreePart {F : Type u} [Field F] [CharZero F] (p : F[X]) (hp : p ≠ 0) :
    ∃ (q : F[X]) (N : ℕ), q.Monic ∧ IsCoprime q q.derivative ∧ q ∣ p ∧ p ∣ q ^ N ∧
      q.natDegree ≤ p.natDegree :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).exists_sqfreePart p hp

theorem monic_separable_split {F : Type u} [Field F] {q : F[X]}
    (hq : q.Monic) (hcop : IsCoprime q q.derivative) :
    q.natDegree = 0 ∨ Irreducible q ∨
      ∃ q₁ q₂ : F[X], q₁.Monic ∧ q₂.Monic ∧ q = q₁ * q₂ ∧
        q₁.natDegree < q.natDegree ∧ q₂.natDegree < q.natDegree ∧
        IsCoprime q₁ q₂ ∧ IsCoprime q₁ q₁.derivative ∧ IsCoprime q₂ q₂.derivative :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).monic_separable_split hq hcop

lemma exists_monic_lift_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {q : B[X]} (hq : q.Monic) :
    ∃ Q : A[X], Q.Monic ∧ Q.map f = q :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).exists_monic_lift_of_surjective f hf hq

lemma exists_clear_denom_poly {B : Type u} [CommRing B] [IsDomain B] (p : (FractionRing B)[X]) :
    ∃ (c : B) (P : B[X]), c ≠ 0 ∧
      P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).exists_clear_denom_poly p

lemma exists_clear_denom_poly_monic {B : Type u} [CommRing B] [IsDomain B]
    {p : (FractionRing B)[X]} (hp : p.Monic) :
    ∃ (c : B) (P : B[X]), c ≠ 0 ∧ P.leadingCoeff = c ∧ P.natDegree = p.natDegree ∧
      P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).exists_clear_denom_poly_monic hp

lemma isLocalization_polynomial_away (B : Type u) [CommRing B] (s : B) :
    let _ : Algebra B[X] (Localization.Away s)[X] :=
      (Polynomial.mapRingHom (algebraMap B (Localization.Away s))).toAlgebra
    IsLocalization.Away (Polynomial.C s) (Localization.Away s)[X] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).isLocalization_polynomial_away B s

theorem bezout_elim_ufd {B : Type u} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    [NormalizationMonoid B] {f g : B[X]} (hfg : IsRelPrime f g) :
    ∃ (u v : B[X]) (r : B), r ≠ 0 ∧ u * f + v * g = Polynomial.C r :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).bezout_elim_ufd hfg

lemma poly2Deriv0_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly1 K) :
    poly2Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).poly2Deriv0_monomial n a

lemma poly2Deriv0_add {K : Type u} [CommRing K] (p q : Poly2 K) :
    poly2Deriv0 (p + q) = poly2Deriv0 p + poly2Deriv0 q :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).poly2Deriv0_add p q

lemma poly3Deriv0_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K) :
    poly3Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n (poly2Deriv0 a) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).poly3Deriv0_monomial n a

lemma poly3Deriv1_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K) :
    poly3Deriv1 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).poly3Deriv1_monomial n a

lemma poly3Deriv0_add {K : Type u} [CommRing K] (p q : Poly3 K) :
    poly3Deriv0 (p + q) = poly3Deriv0 p + poly3Deriv0 q :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).poly3Deriv0_add p q

lemma poly3Deriv1_add {K : Type u} [CommRing K] (p q : Poly3 K) :
    poly3Deriv1 (p + q) = poly3Deriv1 p + poly3Deriv1 q :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).poly3Deriv1_add p q

lemma kaehlerD_poly1 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (a : Poly1 K) :
    KaehlerDifferential.D K R (φ (Polynomial.C (Polynomial.C a))) =
      φ (Polynomial.C (Polynomial.C a.derivative)) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).kaehlerD_poly1 φ a

lemma kaehlerD_poly2 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (p : Poly2 K) :
    KaehlerDifferential.D K R (φ (Polynomial.C p)) =
      φ (Polynomial.C (poly2Deriv0 p)) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (Polynomial.C p.derivative) •
        KaehlerDifferential.D K R (φ (poly3Y1 K)) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).kaehlerD_poly2 φ p

lemma kaehlerD_poly3 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (q : Poly3 K) :
    KaehlerDifferential.D K R (φ q) =
      φ (poly3Deriv0 q) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (poly3Deriv1 q) •
        KaehlerDifferential.D K R (φ (poly3Y1 K)) +
      φ q.derivative •
        KaehlerDifferential.D K R (φ (poly3Y2 K)) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).kaehlerD_poly3 φ q

lemma charZero_of_ringHom {F₁ F₂ : Type u} [Field F₁] [CharZero F₁] [Field F₂]
    (f : F₁ →+* F₂) : CharZero F₂ :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).charZero_of_ringHom f

lemma exists_lift_same_natDegree_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {q : B[X]} (hq : q ≠ 0) :
    ∃ Q : A[X], Q.map f = q ∧ Q.natDegree = q.natDegree ∧ f Q.leadingCoeff = q.leadingCoeff :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).exists_lift_same_natDegree_of_surjective f hf hq

lemma poly_ext {A : Type u} [Semiring A] {p q : A[X]} (h : ∀ n : ℕ, p.coeff n = q.coeff n) :
    p = q :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).poly_ext h

lemma dvd_CC_iff_map_eq_zero_of_ker {K K₁ : Type u} [CommRing K] [CommRing K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hker : RingHom.ker π₁ = Ideal.span {a}) (q : Poly3 K) :
    Polynomial.C (Polynomial.C a) ∣ q ↔ q.map (Polynomial.mapRingHom π₁) = 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).dvd_CC_iff_map_eq_zero_of_ker π₁ hker q

lemma map_ne_zero_iff_quotient {K K₁ : Type u} [CommRing K] [CommRing K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hker : RingHom.ker π₁ = Ideal.span {a}) (B : Poly2 K) :
    B.map π₁ ≠ 0 ↔ B.map (Ideal.Quotient.mk (Ideal.span {a})) ≠ 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).map_ne_zero_iff_quotient π₁ hker B

lemma exists_clear_denom_poly3_level1 {K K₁ : Type u} [Field K] [Field K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) target ∈
      Ideal.span (Set.range fun i =>
        ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (hs i))) :
    ∃ (B : Poly2 K) (W : Poly3 K) (U : Fin m → Poly3 K), B.map π₁ ≠ 0 ∧
      Polynomial.C B * target = W * Polynomial.C (Polynomial.C a) + ∑ i : Fin m, U i * hs i :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker hs target hmem

lemma exists_clear_denom_poly3_poly1 {K : Type u} [Field K]
    (h : Polynomial (Polynomial (FractionRing (Poly1 K)))) :
    let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
    ∃ (c : Poly1 K) (H : Poly3 K), c ≠ 0 ∧
      H.map (Polynomial.mapRingHom ι₀) = Polynomial.C (Polynomial.C (ι₀ c)) * h :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).exists_clear_denom_poly3_poly1 h

lemma exists_clear_denom_poly3_mod {K E₁ : Type u} [Field K] [CommRing E₁]
    {P : Poly2 K} {c₀ : Poly1 K} (hc₀ : c₀ ≠ 0) {p : Polynomial (FractionRing (Poly1 K))}
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : target.map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))) ∈
      Ideal.span (Set.range fun i =>
        (hs i).map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))))) :
    ∃ (c : Poly1 K) (W : Poly3 K) (U : Fin m → Poly3 K), c ≠ 0 ∧
      Polynomial.C (Polynomial.C c) * target = W * Polynomial.C P + ∑ i : Fin m, U i * hs i :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2.{u}).exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP hs target hmem

end FptCech


