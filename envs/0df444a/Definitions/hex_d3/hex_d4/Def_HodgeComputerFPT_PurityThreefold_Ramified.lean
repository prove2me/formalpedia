-- Prove2me | Definitions.hex_d3.hex_d4.Def_HodgeComputerFPT_PurityThreefold_Ramified
-- name    : HodgeComputerFPT_PurityThreefold_Ramified
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:50:47.237246+00:00
-- url     : https://prove2.me/theorems/d3d4a82d-eb7a-503b-b665-dde855515502
-- title:
--   ## Internal Prop Bundles for `FptPurityThreefold` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_Ramified` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityThreefold.lean

import Definitions.hex_f1.hex_e6.Def_HodgeComputerFPT_PurityThreefold_ChartBases2
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamifiedData

variable {K : Type u} [Field K] [CharZero K]

/-- Data certifying that a `K`-algebra `R` is a localization of the ramified chart
`R_2 = Localization.Away (ofBase h.derivative) (CyclicAffine3 K h)`, carrying free `Ω¹`-basis
`![dy₀, dy₁, du]` and ramified cubic cover regularity permanence. -/
structure RamifiedPoly3Data (K R : Type u) [CommRing K] [CommRing R] [Algebra K R] (h : Poly3 K) where
  ψ : CyclicAffine3 K h →ₐ[K] R
  perm_reg_u : ∀ (s : Poly3 K) {c : ℕ} (t : Fin c → Poly3 K),
    IsPermRegular (Localization.Away s) (fun i => awayMap s (finSnoc t h i)) →
    IsPermRegular (Localization.Away (ψ (CyclicAffine3.ofBase s)))
      (fun i => awayMap (ψ (CyclicAffine3.ofBase s))
        (finSnoc (fun j => ψ (CyclicAffine3.ofBase (t j))) (ψ CyclicAffine3.uGen) i))
  h_deriv_unit : IsUnit (ψ (CyclicAffine3.ofBase h.derivative))
  omegaBasis : Module.Basis (Fin 3) R (KaehlerDifferential K R)
  omegaBasis_apply : ∀ i : Fin 3,
    omegaBasis i = KaehlerDifferential.D K R
      (ψ (![CyclicAffine3.ofBase (poly3Y0 K), CyclicAffine3.ofBase (poly3Y1 K), CyclicAffine3.uGen] i))

/-- Base `Poly3 K →ₐ[K] R` map inside `RamifiedPoly3Data`. -/
abbrev RamifiedPoly3Data.φ {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) : Poly3 K →ₐ[K] R :=
  D.ψ.comp CyclicAffine3.ofBase

/-- The canonical `RamifiedPoly3Data` on `R_2 = Localization.Away (ofBase h.derivative) (CyclicAffine3 K h)`. -/
def RamifiedPoly3Data.ofR2 (h : Poly3 K) :
    RamifiedPoly3Data K (Localization.Away (CyclicAffine3.ofBase (h := h) h.derivative)) h where
  ψ := IsScalarTower.toAlgHom K (CyclicAffine3 K h) _
  perm_reg_u s _ t ht := CyclicAffine3.perm_reg_u_localization_away
    (CyclicAffine3.ofBase (h := h) h.derivative) s t ht
  h_deriv_unit := IsLocalization.Away.algebraMap_isUnit (CyclicAffine3.ofBase (h := h) h.derivative)
  omegaBasis := CyclicAffine3.omegaBasisR2 h
  omegaBasis_apply := CyclicAffine3.omegaBasisR2_apply h

/-- `RamifiedPoly3Data` is closed under localization at any element `a : R`. -/
def RamifiedPoly3Data.localization_away {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) (a : R) :
    RamifiedPoly3Data K (Localization.Away a) h where
  ψ := (IsScalarTower.toAlgHom K R (Localization.Away a)).comp D.ψ
  perm_reg_u s c t ht := by
    let R' := Localization.Away a
    let S₁ := Localization.Away (D.φ s)
    let S₁₂ := Localization.Away (algebraMap R S₁ a)
    let S₂₁ := Localization.Away (algebraMap R R' (D.φ s))
    have h1 := D.perm_reg_u s t ht
    have h12 : IsPermRegular S₁₂ (algebraMap S₁ S₁₂ ∘ fun i => awayMap (D.φ s)
        (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen) i)) :=
      IsPermRegular.localization (Submonoid.powers (algebraMap R S₁ a)) S₁₂ h1
    have hloc12 : IsLocalization.Away (a * D.φ s) S₁₂ :=
      IsLocalization.Away.mul (S := S₁) S₁₂ (D.φ s) a
    have hloc21' : IsLocalization.Away (D.φ s * a) S₂₁ :=
      IsLocalization.Away.mul (S := R') S₂₁ a (D.φ s)
    have hloc21 : IsLocalization.Away (a * D.φ s) S₂₁ := by rwa [mul_comm] at hloc21'
    let e : S₁₂ ≃ₐ[R] S₂₁ := IsLocalization.algEquiv (Submonoid.powers (a * D.φ s)) S₁₂ S₂₁
    have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
    have hcomp : (⇑e.toRingEquiv ∘ algebraMap S₁ S₁₂ ∘ fun i => awayMap (D.φ s)
        (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen) i)) =
        fun i => awayMap (algebraMap R R' (D.φ s))
          (finSnoc (fun j => algebraMap R R' (D.φ (t j))) (algebraMap R R' (D.ψ CyclicAffine3.uGen)) i) := by
      funext i
      have hsn : finSnoc (fun j => algebraMap R R' (D.φ (t j))) (algebraMap R R' (D.ψ CyclicAffine3.uGen)) i =
          algebraMap R R' (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen) i) := by
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finSnoc]
      rw [hsn]
      change e (algebraMap S₁ S₁₂ (algebraMap R S₁ _)) = algebraMap R' S₂₁ (algebraMap R R' _)
      rw [← IsScalarTower.algebraMap_apply R S₁ S₁₂, ← IsScalarTower.algebraMap_apply R R' S₂₁]
      exact e.commutes _
    rwa [hcomp] at hreg
  h_deriv_unit := D.h_deriv_unit.map (awayMap a)
  omegaBasis := kaehlerBasisLocalizationAway D.omegaBasis a
  omegaBasis_apply i := kaehlerBasisLocalizationAway_apply D.omegaBasis a i _ (D.omegaBasis_apply i)

omit [CharZero K] in
lemma RamifiedPoly3Data.perm_reg_u_one {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Poly3 K) (finSnoc t h)) :
    IsPermRegular R (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen)) := by
  have h1 : IsPermRegular (Localization.Away (1 : Poly3 K))
      (awayMap (1 : Poly3 K) ∘ finSnoc t h) :=
    IsPermRegular.localization (Submonoid.powers (1 : Poly3 K)) _ ht
  have h2 := D.perm_reg_u 1 t h1
  have hu1 : IsUnit (D.φ (1 : Poly3 K)) := by rw [map_one]; exact isUnit_one
  exact IsPermRegular.of_localization_away_isUnit hu1 h2

omit [CharZero K] in
lemma RamifiedPoly3Data.u_cube {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) :
    (D.ψ CyclicAffine3.uGen) ^ 3 = -(D.φ h) := by
  rw [← map_pow, CyclicAffine3.uGen_cube, map_neg]; rfl

omit [CharZero K] in
lemma RamifiedPoly3Data.h_mem_of_u_mem {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {I : Ideal R} (hu : D.ψ CyclicAffine3.uGen ∈ I) :
    D.φ h ∈ I := by
  have h1 : -(D.φ h) ∈ I := D.u_cube ▸ I.pow_mem_of_mem hu 3 (by norm_num)
  exact neg_neg (D.φ h) ▸ I.neg_mem h1

end RamifiedData

section DehomogDef

variable {K : Type u} [Field K]

def dehomog (k : Fin 4) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval (Fin.insertNth k (1 : MvPolynomial (Fin 3) K) (fun j : Fin 3 => MvPolynomial.X j))

@[simp] lemma dehomog_X_self (k : Fin 4) : dehomog (K := K) k (MvPolynomial.X k) = 1 := by
  simp [dehomog]

@[simp] lemma dehomog_X_succAbove (k : Fin 4) (j : Fin 3) :
    dehomog (K := K) k (MvPolynomial.X (k.succAbove j)) = MvPolynomial.X j := by
  simp [dehomog]

end DehomogDef

/-! ### Internal Prop Bundles for `FptPurityThreefold` -/

structure PurityThreefoldRamBridgesBundle : Prop where
  sqfree_gcd_split :
    ∀ {F : Type u} [Field F] [CharZero F] {h : F[X]}, h ≠ 0 → ∀ (g : F[X]),
      ∃ (d₁ q₁ : F[X]) (N : ℕ), d₁.Monic ∧ q₁.Monic ∧ IsCoprime d₁ q₁ ∧ IsCoprime q₁ g ∧
        d₁ ∣ g ∧ (d₁ * q₁) ∣ h ∧ h ∣ (d₁ * q₁) ^ N
  IsPermRegular_of_three_pairs :
    ∀ {A : Type u} [CommRing A] {a b c : A},
      IsPermRegular A ![a, b] → IsPermRegular A ![a, c] → IsPermRegular A ![b, c] →
      (∀ z u v : A, c * z = u * a + v * b → ∃ w₁ w₂ : A, z = w₁ * a + w₂ * b) →
      IsPermRegular A ![a, b, c]
  prime_C_of_irreducible :
    ∀ {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] {r : A},
      Irreducible r → Prime (Polynomial.C r : A[X])
  isRelPrime_of_prime_not_dvd :
    ∀ {A : Type u} [CommMonoidWithZero A] [IsCancelMulZero A] {p x : A},
      Prime p → ¬p ∣ x → IsRelPrime p x
  irreducible_poly2_of_monic_map_irreducible :
    ∀ {K K₁ : Type u} [Field K] [Field K₁] {b₀ : Poly2 K},
      b₀.Monic → ∀ (π₁ : Poly1 K →+* K₁), Irreducible (b₀.map π₁) → Irreducible b₀
  lift_poly3_level0 :
    ∀ {K K₂ : Type u} [Field K] [CommRing K₂] {a₀ : Poly1 K} {b₀ : Poly2 K}
      (π₂ : Poly2 K →+* K₂), Function.Surjective π₂ →
      RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b₀} →
      ∀ {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K),
      target.map π₂ ∈ Ideal.span (Set.range fun i => (hs i).map π₂) →
      ∃ (W₁ W₂ : Poly3 K) (U : Fin m → Poly3 K),
        target = W₁ * Polynomial.C (Polynomial.C a₀) + W₂ * Polynomial.C b₀ + ∑ i : Fin m, U i * hs i
  vanish_y0_y1_u :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      {h : Poly3 K} (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K} {b₀ : Poly2 K},
      IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h] →
      IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative))) →
      IsUnit (D.φ (Polynomial.C b₀.derivative)) →
      SpecSupportVanishes K R
        ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] 4
  vanish_y0_u :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      {h : Poly3 K} (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K},
      a₀ ≠ 0 → h ≠ 0 → IsRelPrime (Polynomial.C (Polynomial.C a₀)) h →
      IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative))) →
      SpecSupportVanishes K R ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] 4
  vanish_y1_u :
    ∀ {K : Type u} [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]
      {h : Poly3 K} (D : RamifiedPoly3Data K R h) {P : Poly2 K},
      P ≠ 0 → h ≠ 0 → IsRelPrime (Polynomial.C P) h →
      IsUnit (D.φ (Polynomial.C P.derivative)) →
      SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] 4

structure PurityThreefoldRamLevel0aBundle : Prop where
  ramified_level0_irred :
    ∀ {K : Type u} [Field K] [CharZero K] {K₁ K₂ : Type u} [Field K₁] [Field K₂] [CharZero K₂]
      {h : Poly3 K} {a₀ : Poly1 K}, a₀.Monic → Irreducible a₀ →
      ∀ (π₁ : Poly1 K →+* K₁), Function.Surjective π₁ → RingHom.ker π₁ = Ideal.span {a₀} →
      ∀ {b₀ : Poly2 K}, b₀.Monic → Irreducible (b₀.map π₁) →
      ∀ (q₂ : K₁[X] →+* K₂), Function.Surjective q₂ → RingHom.ker q₂ = Ideal.span {b₀.map π₁} →
      ∀ {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
        {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀))
            (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4

structure PurityThreefoldRamLevel0Bundle : Prop where
  specSupportVanishes_ramified_level0 :
    ∀ {K : Type u} [Field K] [CharZero K] {K₁ : Type u} [Field K₁] [CharZero K₁]
      {h : Poly3 K} {a₀ : Poly1 K}, a₀.Monic → Irreducible a₀ →
      ∀ (π₁ : Poly1 K →+* K₁), Function.Surjective π₁ → RingHom.ker π₁ = Ideal.span {a₀} →
      ∀ {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
        {b₀ : Poly2 K}, b₀.map π₁ ≠ 0 → ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀))
            (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4

structure PurityThreefoldRamLevel1Bundle : Prop where
  specSupportVanishes_ramified_level1 :
    ∀ {K : Type u} [Field K] [CharZero K] {h : Poly3 K}
      {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
      {a₀ : Poly1 K}, a₀ ≠ 0 → ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4

structure PurityThreefoldRamLevel2aBundle : Prop where
  ramified_level2_strat_closed :
    ∀ {K : Type u} [Field K] [CharZero K] {h : Poly3 K}
      {S : Type u} [CommRing S] [Algebra K S] (DS : RamifiedPoly3Data K S h)
      (P : Poly2 K) (g : Poly3 K) (c : Poly1 K), c ≠ 0 →
      SpecSupportVanishes K S
        (finSnoc ![DS.φ (Polynomial.C P), DS.φ g, DS.ψ CyclicAffine3.uGen]
          (DS.φ (Polynomial.C (Polynomial.C c)))) 4
  ramified_level2_irred :
    ∀ {K : Type u} [Field K] [CharZero K] {E₁ : Type u} [Field E₁] [CharZero E₁]
      {h g : Poly3 K} {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
      (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K),
      Irreducible p → IsCoprime p p.derivative →
      c₀ ≠ 0 → P.leadingCoeff = c₀ →
      P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
        Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p →
      IsUnit (D.φ (Polynomial.C (Polynomial.C c₀))) →
      ∀ (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁), Function.Surjective qP →
      RingHom.ker qP = Ideal.span {p} →
      SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen] 4

structure PurityThreefoldRamLevel2Bundle : Prop where
  specSupportVanishes_ramified_vgu :
    ∀ {K : Type u} [Field K] [CharZero K] {h g : Poly3 K}, IsRelPrime h g →
      ∀ {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h),
      SpecSupportVanishes K R ![D.φ g, D.ψ CyclicAffine3.uGen] 4
  specSupportVanishes_ramified :
    ∀ {K : Type u} [Field K] [CharZero K] {h f g : Poly3 K},
      IsRelPrime f g → IsRelPrime h g →
      let R₂ := Localization.Away (CyclicAffine3.ofBase (h := h) h.derivative)
      SpecSupportVanishes K R₂
        ![awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase (h * f)),
          awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase g)] 4

structure PurityThreefoldRamSmoothBundle : Prop where
  specSupportVanishes_cyclicAffine3_of_smooth :
    ∀ {K : Type u} [Field K] [CharZero K] {h f g : MvPolynomial (Fin 3) K},
      IsRelPrime f g → IsRelPrime h g →
      (1 : CyclicAffine3 K (mvPoly3Equiv K h)) ∈
        Ideal.span (Set.range
          ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K h),
            CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 h)),
            CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 h)),
            CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 h))]) →
      let h3 := mvPoly3Equiv K h
      SpecSupportVanishes K (CyclicAffine3 K h3)
        ![CyclicAffine3.ofBase (mvPoly3Equiv K (h * f)),
          CyclicAffine3.ofBase (mvPoly3Equiv K g)] 4

structure PurityThreefoldDehomBundle : Prop where
  isRelPrime_dehomog :
    ∀ {K : Type u} [Field K] {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ},
      F.IsHomogeneous dF → G.IsHomogeneous dG → IsRelPrime F G → ∀ (k : Fin 4),
      IsRelPrime (dehomog k F) (dehomog k G)
  smooth_dehomog_cyclicAffine3 :
    ∀ {K : Type u} [Field K] {H : MvPolynomial (Fin 4) K}, H.IsHomogeneous 6 →
      (∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
        Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) →
      ∀ (k : Fin 4),
      let Hk := dehomog k H
      (1 : CyclicAffine3 K (mvPoly3Equiv K Hk)) ∈
        Ideal.span (Set.range
          ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk),
            CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 Hk)),
            CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 Hk)),
            CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 Hk))])

end FptCech


