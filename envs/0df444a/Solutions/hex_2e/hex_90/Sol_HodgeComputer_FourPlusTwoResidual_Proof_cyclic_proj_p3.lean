-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:08:46.480893+00:00
-- url     : https://prove2.me/submissions/b65783fa-85e4-4629-9200-b3b670262c67

import Definitions.hex_52.hex_40.Def_HodgeComputerFPT_Cyclic_Proj

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section ProjProofs

/-- Any bijective graded endomorphism `φ : 𝒜 →+*ᵍ 𝒜` preserves the irrelevant ideal
(`𝒜₊ ≤ 𝒜₊.map φ`), enabling `Proj.map φ` cleanly with zero extra options. -/
theorem irrelevant_le_map_of_graded_bij {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (φ : 𝒜 →+*ᵍ 𝒜) (hφ : Function.Bijective φ) :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
  classical
  intro y hy
  obtain ⟨x, rfl⟩ := hφ.2 y
  refine Ideal.mem_map_of_mem φ.toRingHom ?_
  have hy' : GradedRing.proj 𝒜 0 (φ x) = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 (φ x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant 𝒜
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose 𝒜 (φ x) 0 =
      ⟨φ (DirectSum.decompose 𝒜 x 0 : A), φ.map_mem (DirectSum.decompose 𝒜 x 0).2⟩ := by
    have hsum : φ x = ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
        φ (DirectSum.decompose 𝒜 x d : A) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      exact map_sum φ _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => 𝒜 i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose 𝒜 (φ x) 0 =
        ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : A)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv 𝒜) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]
      rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose 𝒜 x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x 0).2))
      · intro d _ hd0
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0 : (DirectSum.decompose 𝒜 x 0 : A) = 0 :=
        congrArg Subtype.val ((DFinsupp.notMem_support_iff (f := DirectSum.decompose 𝒜 x)).mp h0)
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : A)) 0 : 𝒜 0).1 =
        φ (DirectSum.decompose 𝒜 x 0 : A)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : A)) 0 : 𝒜 0) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      rw [hsum0]; rfl
  have h0eq : φ (DirectSum.decompose 𝒜 x 0 : A) = 0 := by
    have hval : (DirectSum.decompose 𝒜 (φ x) 0 : A) = φ (DirectSum.decompose 𝒜 x 0 : A) :=
      congrArg Subtype.val hdec
    rw [← hval]
    simpa [GradedRing.proj_apply] using hy'
  have hx0 : (DirectSum.decompose 𝒜 x 0 : A) = 0 := hφ.1 (h0eq.trans (map_zero φ).symm)
  simpa [GradedRing.proj_apply] using hx0

/-- Helper: `fromZeroRingHom ≫ awayToSection = (ΓSpecIso _).inv ≫ (toSpecZero 𝒜).appLE ⊤ (basicOpen 𝒜 f) _`. -/
lemma fromZeroRingHom_comp_awayToSection {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f =
      (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) := by
  have h1 : (Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜 =
      Proj.basicOpenToSpec 𝒜 f ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f))) := by
    have h2 := Proj.awayι_toSpecZero 𝒜 f hf hm
    rw [Proj.awayι, Category.assoc, Iso.inv_comp_eq, Proj.basicOpenIsoSpec_hom] at h2
    exact h2
  have happ := congrArg (fun φ : (Proj.basicOpen 𝒜 f).toScheme ⟶ Spec (CommRingCat.of (𝒜 0)) =>
      φ.appTop) h1
  have hL : ((Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜).appTop =
      (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) ≫
        (Proj.basicOpen 𝒜 f).topIso.inv := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hR : (Proj.basicOpenToSpec 𝒜 f ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)))).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv := by
    rw [Scheme.Hom.comp_appTop,
        show (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)))).appTop =
          (Scheme.ΓSpecIso _).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
            (Scheme.ΓSpecIso _).inv by
          rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality],
        Category.assoc, Category.assoc,
        show (Proj.basicOpenToSpec 𝒜 f).appTop = (Proj.basicOpenToSpec 𝒜 f).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
    simp only [Iso.inv_hom_id_assoc]
  rw [hL, hR, ← Category.assoc, ← Category.assoc] at happ
  have happ' := (cancel_mono (Proj.basicOpen 𝒜 f).topIso.inv).mp happ
  rw [Iso.eq_inv_comp]
  simpa only [Category.assoc] using happ'.symm

section P3Proofs

variable (R : Type u) [CommRing R]

lemma sigmaP3Poly_monomial (m : Fin 4 →₀ ℕ) (c : R) :
    sigmaP3Poly R (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m (((-1 : R) ^ (m 2 + m 3)) * c) := by
  have hdef : ∀ p, sigmaP3Poly R p =
      MvPolynomial.aeval (fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i) p :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
    show ¬((2 : Fin 4).val < 2) by decide, show ¬((3 : Fin 4).val < 2) by decide, ↓reduceIte]
  rw [neg_pow, neg_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_four, map_mul, map_pow, map_neg, MvPolynomial.C_1, pow_add]
  ring

lemma sigmaP3Poly_isHomogeneous {n : ℕ} {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous n) :
    (sigmaP3Poly R p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [sigmaP3Poly_monomial]
  intro e he
  rw [MvPolynomial.coeff_monomial] at he
  split_ifs at he with hme
  · subst hme; exact hp (MvPolynomial.mem_support_iff.mp hm)
  · exact absurd rfl he

/-- Chain rule for dehomogenization: `∂_{t_k} (dehomog_i P) = dehomog_i (∂_{i.succAbove k} P)`! -/
lemma pderiv_dehomogPoly (i : Fin 4) (k : Fin 3) (P : MvPolynomial (Fin 4) R) :
    MvPolynomial.pderiv k (dehomogPoly R i P) =
      dehomogPoly R i (MvPolynomial.pderiv (i.succAbove k) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogPoly]
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u j hu =>
    simp only [map_mul, Derivation.leibniz, hu, smul_eq_mul, MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst j
      have hne : i ≠ i.succAbove k := (Fin.succAbove_ne i k).symm
      simp [dehomogPoly_X_self]
    · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hji
      by_cases hkk : k' = k
      · subst k'
        simp [dehomogPoly_X_succAbove, MvPolynomial.pderiv_X]
      · have hne : i.succAbove k' ≠ i.succAbove k := fun h => hkk (Fin.succAbove_right_injective h)
        simp [dehomogPoly_X_succAbove, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hkk,
          Pi.single_eq_of_ne hne]

private lemma p3AwayEquivPoly_invs (i : Fin 4) :
    (p3AwayEquivPolyFwd R i).comp (p3AwayEquivPolyBwd R i) = AlgHom.id R _ ∧
    (p3AwayEquivPolyBwd R i).comp (p3AwayEquivPolyFwd R i) = AlgHom.id R _ := by
  let locToPoly : Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 4) R) →+* MvPolynomial (Fin 3) R :=
    IsLocalization.Away.lift (MvPolynomial.X i)
      (by rw [show (dehomogPoly R i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self R i]; exact isUnit_one)
  let fwd := p3AwayEquivPolyFwd R i
  let bwd := p3AwayEquivPolyBwd R i
  have hloc_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) R) (ha : a ∈ P3Grad R (n • 1)),
      locToPoly (ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) n a ha).val =
        dehomogPoly R i a := fun n a ha => by
    dsimp only [locToPoly, ProjSecAway.mk]
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
        IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]
  constructor
  · apply MvPolynomial.algHom_ext; intro k
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [bwd, p3AwayEquivPolyBwd]
    rw [MvPolynomial.aeval_X]
    exact (hloc_mk 1 _ _).trans (dehomogPoly_X_succAbove R i k)
  · apply AlgHom.ext; intro z
    obtain ⟨n, a, ha, hz⟩ := z.mk_surjective (P3Grad R) (mem_P3Grad_X R i)
    have hz' : z = ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) n a ha := hz.symm
    rw [hz', AlgHom.comp_apply, AlgHom.id_apply]
    change bwd (locToPoly (ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) n a ha).val) = _
    rw [hloc_mk]
    apply HomogeneousLocalization.val_injective
    let L := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 4) R)
    let toL : ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) →ₐ[R] L :=
      { toRingHom := ProjSecAway.valHom (p3ZeroEquiv R) (MvPolynomial.X i)
        commutes' := fun _ => rfl }
    let homogVal : MvPolynomial (Fin 4) R →ₐ[R] L :=
      MvPolynomial.aeval fun j : Fin 4 =>
        (Localization.mk (MvPolynomial.X j)
          (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i)) : L)
    have hcomp_eq : toL.comp (bwd.comp (dehomogPoly R i)) = homogVal := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      dsimp only [homogVal]
      rw [MvPolynomial.aeval_X]
      by_cases hji : j = i
      · subst hji
        rw [dehomogPoly_X_self, map_one, map_one]
        rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        rw [dehomogPoly_X_succAbove]
        change (bwd (MvPolynomial.X k)).val = _
        dsimp only [bwd, p3AwayEquivPolyBwd]
        rw [MvPolynomial.aeval_X]
        change (HomogeneousLocalization.Away.mk (P3Grad R) (mem_P3Grad_X R i) 1
          (MvPolynomial.X (i.succAbove k)) _).val = _
        rw [HomogeneousLocalization.Away.val_mk]
        simp only [pow_one]
    have hhomog_mul : ∀ (m : ℕ) (p : MvPolynomial (Fin 4) R), p ∈ P3Grad R m →
        homogVal p * algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ m) =
          algebraMap (MvPolynomial (Fin 4) R) L p := by
      intro m p hp
      have hmon : ∀ (d : Fin 4 →₀ ℕ) (c : R), Finsupp.weight (1 : Fin 4 → ℕ) d = m →
          homogVal (MvPolynomial.monomial d c) *
              algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ m) =
            algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.monomial d c) := fun d c hd => by
        let invX : L := Localization.mk 1
          (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i))
        have hinv_mul : invX * algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.X i) = 1 := by
          rw [← Localization.mk_one_eq_algebraMap]
          dsimp only [invX]
          rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp⟩
        have hgen : ∀ j : Fin 4, homogVal (MvPolynomial.X j) =
            invX * algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.X j) := fun j => by
          rw [← Localization.mk_one_eq_algebraMap]
          dsimp only [homogVal, invX]
          rw [MvPolynomial.aeval_X, Localization.mk_mul, one_mul, mul_one]
        have heval : homogVal (MvPolynomial.monomial d c) =
            invX ^ m * algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.monomial d c) := by
          rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod, map_prod]
          have hC : homogVal (MvPolynomial.C c) = algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.C c) := by
            simp only [homogVal, MvPolynomial.aeval_C]
            exact IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 4) R) L c
          rw [hC]
          have hprod : ∏ j : Fin 4, homogVal (MvPolynomial.X j ^ d j) =
              invX ^ m * ∏ j : Fin 4, algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.X j ^ d j) := by
            simp_rw [map_pow, hgen, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hsum : ∑ j : Fin 4, d j = m := by
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
              simpa using hd
            rw [hsum]
          rw [hprod]; ring
        rw [heval, mul_assoc, mul_comm (algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.monomial d c)),
            ← mul_assoc, map_pow, ← mul_pow, hinv_mul, one_pow, one_mul]
      conv_lhs => rw [p.as_sum, map_sum, Finset.sum_mul]
      conv_rhs => rw [p.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => hmon d (p.coeff d) (hp (MvPolynomial.mem_support_iff.mp hd))
    have hval_lhs : (bwd (dehomogPoly R i a)).val = homogVal a :=
      congrArg (fun φ : MvPolynomial (Fin 4) R →ₐ[R] L => φ a) hcomp_eq
    rw [hval_lhs]
    have ha_n : a ∈ P3Grad R n := by simpa [smul_eq_mul, mul_one] using ha
    have hunit : IsUnit (algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i)).pow n
    apply hunit.mul_right_cancel
    rw [hhomog_mul n a ha_n]
    change algebraMap (MvPolynomial (Fin 4) R) L a =
      (HomogeneousLocalization.Away.mk (P3Grad R) (mem_P3Grad_X R i) n a ha).val *
        algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ n)
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Subtype.coe_mk]; ring⟩

lemma p3AwayEquivPoly_right_inv (i : Fin 4) :
    (p3AwayEquivPolyFwd R i).comp (p3AwayEquivPolyBwd R i) = AlgHom.id R _ :=
  (p3AwayEquivPoly_invs R i).1

lemma p3AwayEquivPoly_left_inv (i : Fin 4) :
    (p3AwayEquivPolyBwd R i).comp (p3AwayEquivPolyFwd R i) = AlgHom.id R _ :=
  (p3AwayEquivPoly_invs R i).2

end P3Proofs

section CyclicGradedProofs

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

include hH in
omit [CharZero K] in
/-- `SetLike.GradedMonoid` instance for `cyclicGrading K H`. -/
lemma cyclicGradedMonoid : SetLike.GradedMonoid (cyclicGrading K H) where
  one_mem := by
    refine ⟨MvPolynomial.isHomogeneous_one _ _, ?_, ?_⟩ <;> simp
  mul_mem {i j x y} hx hy := by
    have hp0 : (x * y).p0 = x.p0 * y.p0 - H * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
    have hp1 : (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - H * (x.p2 * y.p2) := rfl
    have hp2 : (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl
    have hmul_p : ∀ {a b : ℕ} {p q : MvPolynomial (Fin 4) K},
        (if a ≤ i then p.IsHomogeneous (i - a) else p = 0) →
        (if b ≤ j then q.IsHomogeneous (j - b) else q = 0) →
        if a + b ≤ i + j then (p * q).IsHomogeneous (i + j - (a + b)) else p * q = 0 := by
      intro a b p q hp hq
      by_cases hai : a ≤ i
      · by_cases hbj : b ≤ j
        · simp only [hai, hbj, ↓reduceIte] at hp hq
          have hab : a + b ≤ i + j := by omega
          simp only [hab, ↓reduceIte]
          have h := hp.mul hq
          rwa [show (i - a) + (j - b) = i + j - (a + b) by omega] at h
        · simp only [hbj, ↓reduceIte] at hq
          rw [hq, mul_zero]; split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
      · simp only [hai, ↓reduceIte] at hp
        rw [hp, zero_mul]; split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp0]
      have h00 : (x.p0 * y.p0).IsHomogeneous (i + j) := hx.1.mul hy.1
      have h12 := hmul_p (a := 2) (b := 4) hx.2.1 hy.2.2
      have h21 := hmul_p (a := 4) (b := 2) hx.2.2 hy.2.1
      by_cases h6 : 6 ≤ i + j
      · simp only [show 2 + 4 ≤ i + j by omega, ↓reduceIte] at h12 h21
        have hsum : (H * (x.p1 * y.p2 + x.p2 * y.p1)).IsHomogeneous (i + j) := by
          have := hH.mul (h12.add h21)
          rwa [show 6 + (i + j - 6) = i + j by omega] at this
        exact h00.sub hsum
      · simp only [show ¬(2 + 4 ≤ i + j) by omega, ↓reduceIte] at h12 h21
        rw [h12, h21, add_zero, mul_zero, sub_zero]; exact h00
    · rw [hp1]
      have h01 := hmul_p (a := 0) (b := 2) (by simpa using hx.1) hy.2.1
      have h10 := hmul_p (a := 2) (b := 0) hx.2.1 (by simpa using hy.1)
      have h22 := hmul_p (a := 4) (b := 4) hx.2.2 hy.2.2
      by_cases h2 : 2 ≤ i + j
      · simp only [h2, ↓reduceIte]
        simp only [show 0 + 2 ≤ i + j by omega, ↓reduceIte] at h01 h10
        have hlin : (x.p0 * y.p1 + x.p1 * y.p0).IsHomogeneous (i + j - 2) := h01.add h10
        by_cases h8 : 8 ≤ i + j
        · simp only [show 4 + 4 ≤ i + j by omega, ↓reduceIte] at h22
          have hH22 : (H * (x.p2 * y.p2)).IsHomogeneous (i + j - 2) := by
            have := hH.mul h22
            rwa [show 6 + (i + j - 8) = i + j - 2 by omega] at this
          exact hlin.sub hH22
        · simp only [show ¬(4 + 4 ≤ i + j) by omega, ↓reduceIte] at h22
          rw [h22, mul_zero, sub_zero]; exact hlin
      · simp only [h2, ↓reduceIte]
        simp only [show ¬(0 + 2 ≤ i + j) by omega,
          show ¬(4 + 4 ≤ i + j) by omega, ↓reduceIte] at h01 h10 h22
        rw [h01, h10, h22, add_zero, mul_zero, sub_zero]
    · rw [hp2]
      have h02 := hmul_p (a := 0) (b := 4) (by simpa using hx.1) hy.2.2
      have h11 := hmul_p (a := 2) (b := 2) hx.2.1 hy.2.1
      have h20 := hmul_p (a := 4) (b := 0) hx.2.2 (by simpa using hy.1)
      by_cases h4 : 4 ≤ i + j
      · simp only [h4, ↓reduceIte]
        simp only [show 0 + 4 ≤ i + j by omega, ↓reduceIte] at h02 h11 h20
        exact (h02.add h11).add h20
      · simp only [h4, ↓reduceIte]
        simp only [show ¬(0 + 4 ≤ i + j) by omega, ↓reduceIte] at h02 h11 h20
        rw [h02, h11, h20, add_zero, add_zero]

include hH in
omit [CharZero K] in
lemma cyclicGradedDecomp_left_inv (x : CubicExt (A := MvPolynomial (Fin 4) K) H) :
    DirectSum.coeAddMonoidHom (cyclicGrading K H) (cyclicGradedDecomp K H x) = x := by
  let _ : SetLike.GradedMonoid (cyclicGrading K H) := cyclicGradedMonoid K H hH
  let comp := cyclicGradedComp K H
  let decomp := cyclicGradedDecomp K H
  have hfin : ∀ (p : MvPolynomial (Fin 4) K) (N : ℕ), p.totalDegree < N →
      ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d p = p := by
    intro p N hN
    have hsum := MvPolynomial.sum_homogeneousComponent p
    conv_rhs => rw [← hsum]
    symm
    refine Finset.sum_subset (fun d hd => Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hd; omega)) ?_
    intro d _ hnot
    exact MvPolynomial.homogeneousComponent_eq_zero d p (by
      have := Finset.mem_range.not.mp hnot; omega)
  change (DirectSum.coeAddMonoidHom (cyclicGrading K H)) (decomp x) = x
  have hsum_coe : (DirectSum.coeAddMonoidHom (cyclicGrading K H))
      (DirectSum.mk (fun d => cyclicGrading K H d)
        (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
        (fun d => comp x d.1)) =
      ∑ d ∈ Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5),
        (comp x d : CubicExt H) := by
    have hmk : DirectSum.mk (fun d => cyclicGrading K H d)
        (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
        (fun d => comp x d.1) =
        ∑ d ∈ Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5),
          DirectSum.of (fun d => cyclicGrading K H d) d (comp x d) := by
      apply DirectSum.ext; intro i
      change DFinsupp.mk (β := fun d => cyclicGrading K H d)
          (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
          (fun d => comp x d.1) i = _
      have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → DirectSum ℕ (fun d => cyclicGrading K H d)),
          (∑ d ∈ s, f d) i = ∑ d ∈ s, f d i := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
      rw [DFinsupp.mk_apply, hsum_apply]
      by_cases hi : i ∈ Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5)
      · rw [dif_pos hi, Finset.sum_eq_single i]
        · exact (DirectSum.of_eq_same (β := fun d => cyclicGrading K H d) i (comp x i)).symm
        · intro d _ hdi
          exact DirectSum.of_eq_of_ne (β := fun d => cyclicGrading K H d) d i (comp x d) hdi.symm
        · intro hnot; exact absurd hi hnot
      · rw [dif_neg hi]
        symm
        refine Finset.sum_eq_zero fun d hd =>
          DirectSum.of_eq_of_ne (β := fun d => cyclicGrading K H d) d i (comp x d)
            (fun h => hi (h ▸ hd))
    rw [hmk, map_sum]
    refine Finset.sum_congr rfl fun d _ => DirectSum.coeAddMonoidHom_of _ _ _
  dsimp only [decomp, cyclicGradedDecomp]
  change (DirectSum.coeAddMonoidHom (cyclicGrading K H)) (DirectSum.mk (fun d => cyclicGrading K H d) (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5)) (fun d => comp x d.1)) = x; rw [hsum_coe]
  let N := x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5
  have hp0_sum : (∑ d ∈ Finset.range N, (comp x d : CubicExt H)).p0 =
      ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d x.p0 := by
    induction (Finset.range N) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CubicExt.add_p0, ih]; rfl
  have hp1_sum : (∑ d ∈ Finset.range N, (comp x d : CubicExt H)).p1 =
      ∑ d ∈ Finset.range N, if 2 ≤ d then MvPolynomial.homogeneousComponent (d - 2) x.p1 else 0 := by
    induction (Finset.range N) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CubicExt.add_p1, ih]; rfl
  have hp2_sum : (∑ d ∈ Finset.range N, (comp x d : CubicExt H)).p2 =
      ∑ d ∈ Finset.range N, if 4 ≤ d then MvPolynomial.homogeneousComponent (d - 4) x.p2 else 0 := by
    induction (Finset.range N) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CubicExt.add_p2, ih]; rfl
  apply CubicExt.ext
  · rw [hp0_sum]; exact hfin x.p0 N (by omega)
  · rw [hp1_sum]
    have hsplit : N = 2 + (N - 2) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hhead : ∑ d ∈ Finset.range 2, (if 2 ≤ d then MvPolynomial.homogeneousComponent (d - 2) x.p1 else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hhead, zero_add]
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    exact hfin x.p1 (N - 2) (by omega)
  · rw [hp2_sum]
    have hsplit : N = 4 + (N - 4) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hhead : ∑ d ∈ Finset.range 4, (if 4 ≤ d then MvPolynomial.homogeneousComponent (d - 4) x.p2 else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hhead, zero_add]
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    exact hfin x.p2 (N - 4) (by omega)

include hH in
omit [CharZero K] in
lemma cyclicGradedDecomp_right_inv (g : DirectSum ℕ (fun d => cyclicGrading K H d)) :
    cyclicGradedDecomp K H (DirectSum.coeAddMonoidHom (cyclicGrading K H) g) = g := by
  let _ : SetLike.GradedMonoid (cyclicGrading K H) := cyclicGradedMonoid K H hH
  let comp := cyclicGradedComp K H
  let decomp := cyclicGradedDecomp K H
  have hmk_apply : ∀ (s : Finset ℕ) (f : ∀ j : s, cyclicGrading K H j.1) (d : ℕ),
      DirectSum.mk (fun d => cyclicGrading K H d) s f d =
        if hd : d ∈ s then f ⟨d, hd⟩ else 0 := fun s f d => DFinsupp.mk_apply
  induction g using DirectSum.induction_on with
  | zero =>
    apply DirectSum.ext; intro d; apply Subtype.ext
    change (decomp 0 d : CubicExt H) = 0
    dsimp only [decomp, cyclicGradedDecomp]
    rw [hmk_apply]
    split_ifs <;> [apply CubicExt.ext <;> simp [cyclicGradedComp]; rfl]
  | of i x =>
    apply DirectSum.ext; intro d; apply Subtype.ext
    rw [DirectSum.coeAddMonoidHom_of]
    have hcomp_eq : ∀ (n m : ℕ) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous m →
        MvPolynomial.homogeneousComponent n p = if n = m then p else 0 :=
      fun n m p hp => MvPolynomial.homogeneousComponent_of_mem hp
    have hd_val : (decomp (x : CubicExt H) d : CubicExt H) =
        if d ∈ Finset.range ((x : CubicExt H).p0.totalDegree + (x : CubicExt H).p1.totalDegree +
            (x : CubicExt H).p2.totalDegree + 5) then (comp (x : CubicExt H) d : CubicExt H) else 0 := by
      dsimp only [decomp, cyclicGradedDecomp]
      rw [hmk_apply]
      split_ifs <;> rfl
    rw [hd_val]
    by_cases hdi : d = i
    · subst hdi
      by_cases hx0 : (x : CubicExt H) = 0
      · rw [show x = 0 from Subtype.ext hx0, map_zero]
        split_ifs <;> [apply CubicExt.ext <;> simp [comp, cyclicGradedComp]; rfl]
      · have hmem_range : d ∈ Finset.range ((x : CubicExt H).p0.totalDegree +
            (x : CubicExt H).p1.totalDegree + (x : CubicExt H).p2.totalDegree + 5) := by
          rw [Finset.mem_range]
          have hdeg_bound : ∀ {m : ℕ} {p : MvPolynomial (Fin 4) K}, p.IsHomogeneous m → p ≠ 0 →
              m ≤ p.totalDegree := fun {m p} hp hne => by
            obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
            have hw := hp (MvPolynomial.mem_support_iff.mp he)
            have hle := MvPolynomial.le_totalDegree he
            rw [Finsupp.weight_apply, Finsupp.sum] at hw
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
            exact hw.symm.trans_le hle
          by_cases hp0 : (x : CubicExt H).p0 ≠ 0
          · have := hdeg_bound x.2.1 hp0; omega
          · push Not at hp0
            by_cases hp1 : (x : CubicExt H).p1 ≠ 0
            · have h1 := x.2.2.1
              by_cases h2 : 2 ≤ d
              · simp only [h2, ↓reduceIte] at h1
                have := hdeg_bound h1 hp1; omega
              · simp only [h2, ↓reduceIte] at h1; exact absurd h1 hp1
            · push Not at hp1
              by_cases hp2 : (x : CubicExt H).p2 ≠ 0
              · have h2 := x.2.2.2
                by_cases h4 : 4 ≤ d
                · simp only [h4, ↓reduceIte] at h2
                  have := hdeg_bound h2 hp2; omega
                · simp only [h4, ↓reduceIte] at h2; exact absurd h2 hp2
              · push Not at hp2
                exact absurd (CubicExt.ext hp0 hp1 hp2) hx0
        rw [if_pos hmem_range, DirectSum.of_eq_same]
        apply CubicExt.ext
        · exact hcomp_eq d d _ x.2.1 |>.trans (if_pos rfl)
        · have h1 := x.2.2.1
          dsimp only [comp, cyclicGradedComp]; split_ifs at h1 ⊢
          · exact (hcomp_eq (d - 2) (d - 2) _ h1).trans (if_pos rfl)
          · exact h1.symm
        · have h2 := x.2.2.2
          dsimp only [comp, cyclicGradedComp]; split_ifs at h2 ⊢
          · exact (hcomp_eq (d - 4) (d - 4) _ h2).trans (if_pos rfl)
          · exact h2.symm
    · have hof : DirectSum.of (fun k => cyclicGrading K H k) i x d = 0 :=
        DirectSum.of_eq_of_ne (β := fun k => cyclicGrading K H k) i d x hdi
      rw [hof]
      split_ifs with hmem
      · apply CubicExt.ext
        · exact (hcomp_eq d i _ x.2.1).trans (if_neg hdi)
        · have h1 := x.2.2.1
          dsimp only [comp, cyclicGradedComp]; split_ifs at h1 ⊢
          · exact (hcomp_eq (d - 2) (i - 2) _ h1).trans (if_neg (by omega))
          · simp [h1]
          · rfl
          · rfl
        · have h2 := x.2.2.2
          dsimp only [comp, cyclicGradedComp]; split_ifs at h2 ⊢
          · exact (hcomp_eq (d - 4) (i - 4) _ h2).trans (if_neg (by omega))
          · simp [h2]
          · rfl
          · rfl
      · rfl
  | add g₁ g₂ ih₁ ih₂ =>
    apply DirectSum.ext; intro d; apply Subtype.ext
    have hcomp_add : ∀ y z, (comp (y + z) d : CubicExt H) = (comp y d : CubicExt H) + (comp z d : CubicExt H) := by
      intro y z; apply CubicExt.ext <;> dsimp only [comp, cyclicGradedComp]
      · exact map_add _ y.p0 z.p0
      · by_cases h2 : 2 ≤ d <;> simp [h2, map_add]
      · by_cases h4 : 4 ≤ d <;> simp [h4, map_add]
    have hdecomp_eq : ∀ y : CubicExt H, ∀ d', (decomp y d' : CubicExt H) = (comp y d' : CubicExt H) := by
      intro y d'
      dsimp only [decomp, cyclicGradedDecomp]
      rw [hmk_apply]
      by_cases hd' : d' ∈ Finset.range (y.p0.totalDegree + y.p1.totalDegree + y.p2.totalDegree + 5)
      · simp [hd', comp]
      · simp only [hd', ↓reduceDIte, ZeroMemClass.coe_zero]
        have hgt : y.p0.totalDegree + y.p1.totalDegree + y.p2.totalDegree + 5 ≤ d' :=
          Nat.le_of_not_lt (Finset.mem_range.not.mp hd')
        symm; apply CubicExt.ext <;> dsimp only [comp, cyclicGradedComp]
        · exact MvPolynomial.homogeneousComponent_eq_zero d' y.p0 (by omega)
        · split_ifs
          · exact MvPolynomial.homogeneousComponent_eq_zero (d' - 2) y.p1 (by omega)
          · rfl
        · split_ifs
          · exact MvPolynomial.homogeneousComponent_eq_zero (d' - 4) y.p2 (by omega)
          · rfl
    have h1 := congrArg (fun t => (t d : CubicExt H)) ih₁
    have h2 := congrArg (fun t => (t d : CubicExt H)) ih₂
    rw [map_add, hdecomp_eq, hcomp_add, ← hdecomp_eq, ← hdecomp_eq, h1, h2]
    rfl

end CyclicGradedProofs

end ProjProofs

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.CyclicProjProp.{u} where
  irrelevant_le_map_of_graded_bij := @FptCyclicHomotopy.irrelevant_le_map_of_graded_bij.{u, u}
  fromZeroRingHom_comp_awayToSection := @FptCyclicHomotopy.fromZeroRingHom_comp_awayToSection.{u, u}
  sigmaP3Poly_monomial := @FptCyclicHomotopy.sigmaP3Poly_monomial.{u}
  sigmaP3Poly_isHomogeneous := @FptCyclicHomotopy.sigmaP3Poly_isHomogeneous.{u}
  pderiv_dehomogPoly := @FptCyclicHomotopy.pderiv_dehomogPoly.{u}
  p3AwayEquivPoly_right_inv := @FptCyclicHomotopy.p3AwayEquivPoly_right_inv.{u}
  p3AwayEquivPoly_left_inv := @FptCyclicHomotopy.p3AwayEquivPoly_left_inv.{u}
  cyclicGradedMonoid := fun K _ _ => @FptCyclicHomotopy.cyclicGradedMonoid.{u} K _
  cyclicGradedDecomp_left_inv := fun K _ _ => @FptCyclicHomotopy.cyclicGradedDecomp_left_inv.{u} K _
  cyclicGradedDecomp_right_inv := fun K _ _ => @FptCyclicHomotopy.cyclicGradedDecomp_right_inv.{u} K _
