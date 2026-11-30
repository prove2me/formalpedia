-- Prove2me | solution 1 for APSCounting893.Main.approximate_monic_root_residue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:21:03.978339+00:00
-- url     : https://prove2.me/submissions/0f75a26a-ee6f-48d4-940e-7f07755f2c06

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_89.hex_4c.Def_APSCounting893_Main_LineGeometry
import Theorems.hex_ab.hex_e0.Thm_HahnSeries_hasRamBound_natDegree_factorial_of_isRoot
import Theorems.hex_bb.hex_dc.Thm_HahnSeries_isAlgClosed_rat
import Theorems.hex_81.hex_fd.Thm_HahnSeries_mem_puiseuxRamSubfield_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open Polynomial HahnSeries
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main

noncomputable def seriesValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma mem_seriesValuationRing (z : PuiseuxAmbient) :
    z ∈ seriesValuationRing ↔ 0 ≤ z.orderTop := Iff.rfl

lemma orderTop_nonnegative_of_monic_root (z : PuiseuxAmbient)
    (p : Polynomial PuiseuxAmbient) (hp : p.Monic)
    (hcoeff : ∀ i, 0 ≤ (p.coeff i).orderTop) (hz : p.eval z = 0) :
    0 ≤ z.orderTop := by
  classical
  let T := seriesValuationRing.toSubring
  have hT : (↑p.coeffs : Set PuiseuxAmbient) ⊆ T := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact hcoeff i
  letI : IsFractionRing T PuiseuxAmbient :=
    inferInstanceAs (IsFractionRing seriesValuationRing PuiseuxAmbient)
  letI : IsIntegrallyClosed T := inferInstanceAs (IsIntegrallyClosed seriesValuationRing)
  have hint : IsIntegral T z := by
    refine ⟨p.toSubring T hT, (Polynomial.monic_toSubring _ _ _).mpr hp, ?_⟩
    change Polynomial.eval₂ T.subtype z (p.toSubring T hT) = 0
    rw [← Polynomial.eval_map, Polynomial.map_toSubring]
    exact hz
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hu]
  exact u.property

noncomputable def ramOneAlgHom : LaurentSeries ℂ →ₐ[ℂ] PuiseuxAmbient where
  toRingHom := HahnSeries.puiseuxRamEmb (by decide : 0 < 1)
  commutes' c := by
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
    exact HahnSeries.embDomainRingHom_C (R := ℂ)

noncomputable def rationalSeriesHom : RatFunc ℂ →ₐ[ℂ] PuiseuxAmbient where
  toRingHom := ramOneAlgHom.toRingHom.comp (algebraMap (RatFunc ℂ) (LaurentSeries ℂ))
  commutes' c := by
    change ramOneAlgHom (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap ℂ (RatFunc ℂ) c)) = _
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
    have hL : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (algebraMap ℂ (Polynomial ℂ) c) =
        algebraMap ℂ (LaurentSeries ℂ) c := by
      rw [HahnSeries.algebraMap_apply',
        ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (PowerSeries ℂ)]
      simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
    rw [hL]
    exact ramOneAlgHom.commutes c

lemma rationalSeriesHom_X :
    rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) =
      HahnSeries.single (1 : ℚ) (1 : ℂ) := by
  change ramOneAlgHom (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) RatFunc.X) = _
  rw [RatFunc.coe_X]
  change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ℂ)) = _
  rw [HahnSeries.embDomain_single]
  simp [HahnSeries.ramScale]

lemma rationalSeriesHom_puiseux (r : RatFunc ℂ) :
    HahnSeries.HasRamBound 1 (rationalSeriesHom r) := by
  apply (HahnSeries.mem_puiseuxRamSubfield_iff (by decide : 0 < 1)).mp
  exact ⟨algebraMap (RatFunc ℂ) (LaurentSeries ℂ) r, rfl⟩

lemma rationalSeriesHom_unique {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) :
    rho.toRingHom.comp (algebraMap (RatFunc ℂ) M) = rationalSeriesHom.toRingHom := by
  apply IsFractionRing.ringHom_ext (A := Polynomial ℂ)
  have hpoly : (rho.toRingHom.comp (algebraMap (RatFunc ℂ) M)).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      rationalSeriesHom.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (algebraMap ℂ (Polynomial ℂ) c))) =
        rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (algebraMap ℂ (Polynomial ℂ) c))
      rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
        ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) M]
      exact (rho.commutes c).trans (rationalSeriesHom.commutes c).symm
    · change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) X)) =
        rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) X)
      rw [rationalSeriesHom_X]
      exact ht
  exact fun p => RingHom.congr_fun hpoly p

lemma algebraic_image_puiseux {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] [Algebra.IsAlgebraic (RatFunc ℂ) M]
    (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) (z : M) : IsPuiseux (rho z) := by
  classical
  have hz : IsIntegral (RatFunc ℂ) z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  let q := (minpoly (RatFunc ℂ) z).map rationalSeriesHom.toRingHom
  have hq : q ≠ 0 := (minpoly.monic hz).map rationalSeriesHom.toRingHom |>.ne_zero
  have hcoeff : ∀ i, HahnSeries.HasRamBound 1 (q.coeff i) := by
    intro i
    simpa [q] using rationalSeriesHom_puiseux ((minpoly (RatFunc ℂ) z).coeff i)
  have hroot : q.IsRoot (rho z) := by
    have heq := rationalSeriesHom_unique rho ht
    change q.eval (rho z) = 0
    dsimp only [q]
    rw [Polynomial.eval_map]
    rw [← heq]
    rw [← Polynomial.eval₂_map]
    change Polynomial.eval₂ rho.toRingHom (rho.toRingHom z)
      ((minpoly (RatFunc ℂ) z).map (algebraMap (RatFunc ℂ) M)) = 0
    rw [Polynomial.eval₂_at_apply]
    simpa using congrArg rho (minpoly.aeval (RatFunc ℂ) z)
  exact ⟨q.natDegree.factorial, Nat.factorial_pos _,
    (HahnSeries.mem_puiseuxRamSubfield_iff (Nat.factorial_pos _)).mpr
      (HahnSeries.hasRamBound_natDegree_factorial_of_isRoot hq hcoeff hroot)⟩

lemma polynomial_image_nonnegative {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) (p : Polynomial ℂ) :
    0 ≤ (rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) p))).orderTop := by
  let f : Polynomial ℂ →+* PuiseuxAmbient :=
    rho.toRingHom.comp ((algebraMap (RatFunc ℂ) M).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)))
  have hc (c : ℂ) : f (Polynomial.C c) ∈ seriesValuationRing := by
    change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ)
      (algebraMap ℂ (Polynomial ℂ) c))) ∈ seriesValuationRing
    rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) M, rho.commutes]
    rw [mem_seriesValuationRing]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    by_cases hc : c = 0
    · simp [hc]
    · rw [HahnSeries.orderTop_single hc]
      exact le_rfl
  have hX : f Polynomial.X ∈ seriesValuationRing := by
    change (HahnSeries.addVal ℚ ℂ) (f Polynomial.X) ≥ 0
    change 0 ≤ (f Polynomial.X).orderTop
    change 0 ≤ (rho (algebraMap (RatFunc ℂ) M
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X))).orderTop
    rw [ht]
    simp
  have hf : f p ∈ seriesValuationRing := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using seriesValuationRing.add_mem _ _ hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact seriesValuationRing.mul_mem _ _ (hc c) (seriesValuationRing.pow_mem hX n)
  exact hf

end APSCounting893.Main



end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma orderTop_nonnegative_of_monic_eval (p : Polynomial ℂ) (hp : p.Monic)
    (hDegree : 0 < p.natDegree) (z : PuiseuxAmbient)
    (hEval : 0 ≤ (Polynomial.eval₂ HahnSeries.C z p).orderTop) :
    0 ≤ z.orderTop := by
  classical
  let v : PuiseuxAmbient := Polynomial.eval₂ HahnSeries.C z p
  let q : Polynomial PuiseuxAmbient := p.map (HahnSeries.C : ℂ →+* PuiseuxAmbient)-Polynomial.C v
  have hMap : (p.map (HahnSeries.C : ℂ →+* PuiseuxAmbient)).Monic := hp.map _
  have hDegreeMap : 0 < (p.map (HahnSeries.C : ℂ →+* PuiseuxAmbient)).degree := by
    rw [←Polynomial.natDegree_pos_iff_degree_pos,Polynomial.natDegree_map]
    exact hDegree
  have hQ : q.Monic := hMap.sub_of_left
    ((Polynomial.degree_C_le : (Polynomial.C v).degree ≤ 0).trans_lt hDegreeMap)
  have hConstant (c : ℂ) : 0 ≤ (HahnSeries.C c : PuiseuxAmbient).orderTop := by
    exact HahnSeries.orderTop_single_le
  have hCoefficients : ∀ i,0 ≤ (q.coeff i).orderTop := by
    intro i
    change 0 ≤ ((p.map (HahnSeries.C : ℂ →+* PuiseuxAmbient)).coeff i-(Polynomial.C v).coeff i).orderTop
    apply le_trans _ HahnSeries.min_orderTop_le_orderTop_sub
    apply le_min
    · simpa only [Polynomial.coeff_map] using hConstant (p.coeff i)
    · by_cases hi : i=0
      · subst i
        simpa only [Polynomial.coeff_C_zero] using hEval
      · simp only [Polynomial.coeff_C,if_neg hi,HahnSeries.orderTop_zero]
        exact le_top
  have hRoot : q.eval z=0 := by
    simp only [q,Polynomial.eval_sub,Polynomial.eval_map,Polynomial.eval_C]
    exact sub_self v
  exact orderTop_nonnegative_of_monic_root z q hQ hCoefficients hRoot
end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial HahnSeries
namespace APSCounting893.Main

lemma coeff_zero_mul_nonnegative (x y : PuiseuxAmbient)
    (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hxo : 0 ≤ x.order := HahnSeries.zero_le_orderTop_iff.mp hx
  have hyo : 0 ≤ y.order := HahnSeries.zero_le_orderTop_iff.mp hy
  by_cases hxord : x.order = 0
  · by_cases hyord : y.order = 0
    · simpa only [HahnSeries.leadingCoeff_eq, hxord, hyord, add_zero] using HahnSeries.coeff_mul_order_add_order x y
    · have hpos : 0 < y.order := lt_of_le_of_ne hyo (Ne.symm hyord)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, mul_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hx0 hy0, hxord, zero_add]
      exact hpos
  · have hpos : 0 < x.order := lt_of_le_of_ne hxo (Ne.symm hxord)
    rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, zero_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_mul hx0 hy0]
    exact lt_of_lt_of_le hpos (le_add_of_nonneg_right hyo)

noncomputable def seriesResidueHom : seriesValuationRing →+* ℂ where
  toFun s := s.val.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := coeff_zero_mul_nonnegative x.val y.val x.property y.property

noncomputable def constantSeriesHom : ℂ →+* seriesValuationRing where
  toFun c := ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
  map_zero' := Subtype.ext (HahnSeries.C.map_zero)
  map_one' := Subtype.ext (HahnSeries.C.map_one)
  map_add' a b := Subtype.ext (HahnSeries.C.map_add a b)
  map_mul' a b := Subtype.ext (HahnSeries.C.map_mul a b)

lemma seriesResidue_constant (c : ℂ) : seriesResidueHom (constantSeriesHom c) = c := by
  simp [seriesResidueHom, constantSeriesHom]

lemma residue_polynomial_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 ≤ (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    MvPolynomial.eval (fun i => (y i).coeff 0) p = 0 := by
  let z : Fin m → seriesValuationRing := fun i => ⟨y i, hy i⟩
  have hz : MvPolynomial.eval₂ constantSeriesHom z p = 0 := by
    apply Subtype.val_injective
    change seriesValuationRing.subtype (MvPolynomial.eval₂ constantSeriesHom z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  have h := congrArg seriesResidueHom hz
  rw [MvPolynomial.hom_eval₂, map_zero] at h
  have hc : seriesResidueHom.comp constantSeriesHom = RingHom.id ℂ := by
    ext c
    exact seriesResidue_constant c
  rw [hc] at h
  exact h

lemma series_eval_substitution {n m : ℕ} (F : PolynomialMap ℂ n m)
    (p : Polynomials ℂ m) (x : Affine PuiseuxAmbient n) :
    MvPolynomial.eval₂ HahnSeries.C x (eval₂Hom MvPolynomial.C F p) =
      MvPolynomial.eval₂ HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) p := by
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  exact RingHom.congr_fun heq p

lemma residue_output_mem_imageClosure {n m : ℕ} (F : PolynomialMap ℂ n m)
    (x : Affine PuiseuxAmbient n) (y : Affine PuiseuxAmbient m)
    (hy : ∀ j, y j = MvPolynomial.eval₂ HahnSeries.C x (F j))
    (horder : ∀ j, 0 ≤ (y j).orderTop) :
    (fun j => (y j).coeff 0) ∈ imageClosure F := by
  intro p hp
  have hpker : eval₂Hom MvPolynomial.C F p = 0 := by
    rw [image_vanishingIdeal_eq_kernel] at hp
    exact hp
  have hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0 := by
    have h := congrArg (MvPolynomial.eval₂Hom HahnSeries.C x) hpker
    rw [map_zero] at h
    change MvPolynomial.eval₂ HahnSeries.C x (eval₂Hom MvPolynomial.C F p) = 0 at h
    rw [series_eval_substitution, ← funext hy] at h
    exact h
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
    residue_polynomial_relation p y horder hrel

lemma series_polynomial_nonnegative {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 ≤ (y i).orderTop) :
    0 ≤ (MvPolynomial.eval₂ HahnSeries.C y p).orderTop := by
  let z : Fin m → seriesValuationRing := fun i => ⟨y i, hy i⟩
  let r := MvPolynomial.eval₂ constantSeriesHom z p
  have heq : r.val = MvPolynomial.eval₂ HahnSeries.C y p := by
    change seriesValuationRing.subtype (MvPolynomial.eval₂ constantSeriesHom z p) = _
    rw [MvPolynomial.hom_eval₂]
    rfl
  rw [← heq]
  exact r.property

lemma monic_from_relation {A : Type} [CommRing A] [Nontrivial A] {d : ℕ} (a : Fin d → A) :
    (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ i.val).Monic := by
  classical
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le (by simp)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact Polynomial.natDegree_mul_le.trans (by simpa using i.isLt.le)
  · have hcoeff (i : Fin d) : (Polynomial.C (a i) * Polynomial.X ^ i.val).coeff d = 0 := by
      simp [ne_of_gt i.isLt, Ne.symm (ne_of_gt i.isLt)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
      hcoeff, Finset.sum_const_zero, add_zero]

lemma lineSolution_output_integral (F : ReducedMap) (D : LineData F)
    (z : Affine PuiseuxAmbient (F.n + (F.n + 1))) (hz : z ∈ lineSolutions F D) :
    ∀ j : Fin (F.n + 1), PuiseuxIntegral (z (j.natAdd F.n)) := by
  classical
  let x : Affine PuiseuxAmbient F.n := fun i => z (i.castAdd (F.n + 1))
  let y : Affine PuiseuxAmbient (F.n + 1) := fun j => z (j.natAdd F.n)
  have hy : ∀ j, y j = MvPolynomial.eval₂ HahnSeries.C x (F.F j) := hz.2.1
  let v : Affine PuiseuxAmbient F.n := fun j => HahnSeries.C (D.alpha j) * HahnSeries.single (1 : ℚ) (1 : ℂ)
  have hv (j : Fin F.n) : 0 ≤ (v j).orderTop := by
    dsimp only [v]
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp only [zero_add, mul_one]
    exact (show (0 : WithTop ℚ) ≤ 1 by norm_num).trans HahnSeries.orderTop_single_le
  have hnorm (j : Fin F.n) : MvPolynomial.eval₂ HahnSeries.C y (normalizationPolynomials D.c j) = v j := by
    change (MvPolynomial.eval₂Hom HahnSeries.C y)
      (MvPolynomial.X j.castSucc - MvPolynomial.C (D.c j) * MvPolynomial.X (Fin.last F.n)) = v j
    simp only [map_sub, map_mul, eval₂Hom_X', eval₂Hom_C]
    exact hz.2.2 j
  intro j
  refine ⟨hz.1 _, ?_⟩
  obtain ⟨d, hd, A, hA⟩ := D.normalization.2.2.2 j
  let Q : Polynomials ℂ (F.n + 1) := MvPolynomial.X j ^ d + ∑ i : Fin d,
    eval₂Hom MvPolynomial.C (normalizationPolynomials D.c) (A i) * MvPolynomial.X j ^ i.val
  have hQI : Q ∈ vanishingIdeal ℂ (imageClosure F.F) := by
    intro w hw
    simpa only [Q, aeval_def, Algebra.algebraMap_self, eval₂_id, map_add, map_sum, map_mul,
      map_pow, eval_X, evaluation_substitution] using hA w hw
  have hQker : eval₂Hom MvPolynomial.C F.F Q = 0 := by
    have hI : Q ∈ vanishingIdeal ℂ (Set.range (evaluate F.F)) := by
      simpa only [imageClosure, vanishingIdeal_zClosure] using hQI
    rw [image_vanishingIdeal_eq_kernel] at hI
    exact hI
  have hseries := congrArg (MvPolynomial.eval₂Hom HahnSeries.C x) hQker
  rw [map_zero] at hseries
  change MvPolynomial.eval₂ HahnSeries.C x (eval₂Hom MvPolynomial.C F.F Q) = 0 at hseries
  rw [series_eval_substitution, ← funext hy] at hseries
  let a : Fin d → PuiseuxAmbient := fun i => MvPolynomial.eval₂ HahnSeries.C v (A i)
  have hcoeff (i : Fin d) : (MvPolynomial.eval₂Hom HahnSeries.C y)
      (eval₂Hom MvPolynomial.C (normalizationPolynomials D.c) (A i)) = a i := by
    change MvPolynomial.eval₂ HahnSeries.C y (eval₂Hom MvPolynomial.C (normalizationPolynomials D.c) (A i)) = a i
    rw [series_eval_substitution, funext hnorm]
  have heq : y j ^ d + ∑ i : Fin d, a i * y j ^ i.val = 0 := by
    change (MvPolynomial.eval₂Hom HahnSeries.C y) Q = 0 at hseries
    simpa only [Q, map_add, map_sum, map_mul, map_pow, eval₂Hom_X', hcoeff] using hseries
  let av : Fin d → seriesValuationRing := fun i => ⟨a i, series_polynomial_nonnegative (A i) v hv⟩
  let qv : Polynomial seriesValuationRing := Polynomial.X ^ d + ∑ i : Fin d,
    Polynomial.C (av i) * Polynomial.X ^ i.val
  let q := qv.map seriesValuationRing.subtype
  apply orderTop_nonnegative_of_monic_root (y j) q
  · exact (monic_from_relation av).map _
  · intro i
    change 0 ≤ (q.coeff i).orderTop
    dsimp only [q]
    rw [Polynomial.coeff_map]
    exact (qv.coeff i).property
  · simpa [q, qv, Polynomial.map_sum, Polynomial.eval_finsetSum, av] using heq

lemma lineSolution_residue_zeroFiber (F : ReducedMap) (D : LineData F)
    (z : Affine PuiseuxAmbient (F.n + (F.n + 1))) (hz : z ∈ lineSolutions F D) :
    outputResidue F z ∈ zeroFiber F D.c := by
  have hint := lineSolution_output_integral F D z hz
  constructor
  · exact residue_output_mem_imageClosure F.F
      (fun i => z (i.castAdd (F.n + 1))) (fun j => z (j.natAdd F.n)) hz.2.1
      (fun j => (hint j).2)
  · funext j
    have h := congrArg (fun s : PuiseuxAmbient => s.coeff 0) (hz.2.2 j)
    simpa [normalization, evaluate, normalizationPolynomials, outputResidue, residue,
      HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul] using h

lemma zero_fiber_residues_forward (F : ReducedMap) (D : LineData F) :
    ∀ z ∈ lineSolutions F D,
      (∀ j : Fin (F.n + 1), PuiseuxIntegral (z (j.natAdd F.n))) ∧
        outputResidue F z ∈ zeroFiber F D.c := by
  intro z hz
  exact ⟨lineSolution_output_integral F D z hz, lineSolution_residue_zeroFiber F D z hz⟩

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_series_residue (p : Polynomial ℂ) (z : PuiseuxAmbient)
    (hz : 0 ≤ z.orderTop) :
    (Polynomial.eval₂ HahnSeries.C z p).coeff 0=p.eval (z.coeff 0) := by
  let u : seriesValuationRing := ⟨z,hz⟩
  let v := Polynomial.eval₂ constantSeriesHom u p
  have hValue : v.val=Polynomial.eval₂ HahnSeries.C z p := by
    change seriesValuationRing.subtype (Polynomial.eval₂ constantSeriesHom u p)=_
    rw [Polynomial.hom_eval₂]
    rfl
  have hc : seriesResidueHom.comp constantSeriesHom=RingHom.id ℂ := by
    ext c
    exact seriesResidue_constant c
  have h := Polynomial.hom_eval₂ p constantSeriesHom seriesResidueHom u
  rw [hc] at h
  change v.val.coeff 0=p.eval (z.coeff 0) at h
  rw [hValue] at h
  exact h
lemma approximate_monic_root_residue_proof (p : Polynomial ℂ) (hp : p.Monic)
    (hDegree : 0 < p.natDegree) (z : PuiseuxAmbient)
    (hEval : 0 < (Polynomial.eval₂ HahnSeries.C z p).orderTop) :
    0 ≤ z.orderTop ∧ p.eval (z.coeff 0)=0 := by
  have hz := orderTop_nonnegative_of_monic_eval p hp hDegree z (le_of_lt hEval)
  refine ⟨hz,?_⟩
  rw [←polynomial_series_residue p z hz]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop hEval
end APSCounting893.Main
end Component_4

open APSCounting893.Main
theorem solution (p : Polynomial ℂ) (hp : p.Monic)
    (hDegree : 0 < p.natDegree) (z : PuiseuxAmbient)
    (hEval : 0 < (Polynomial.eval₂ HahnSeries.C z p).orderTop) :
    0 ≤ z.orderTop ∧ p.eval (z.coeff 0)=0 := by
  exact APSCounting893.Main.approximate_monic_root_residue_proof p hp hDegree z hEval
