-- Prove2me | solution 1 for FourCubes.Minimum.minimum_dominant_branch_denominator_open
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:00:14.783092+00:00
-- url     : https://prove2.me/submissions/689b52d4-73e8-4280-9c58-0b3d331a1127

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Theorems.hex_3a.hex_75.Thm_FourCubes_Minimum_fractionRing_finite_of_trdeg_le
import Theorems.hex_13.hex_30.Thm_FourCubes_Minimum_minimum_branch_component_trdeg_le

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Algebra Cardinal MvPolynomial

private theorem trdeg_fraction_ring {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] :
    trdeg K (FractionRing R) = trdeg K R := by
  letI : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have h := trdeg_add_eq K R (A := FractionRing R)
  rw [trdeg_eq_zero (R := R) (A := FractionRing R),add_zero] at h
  exact h.symm

private theorem minimum_rational_table_trdeg : trdeg ℚ minimumRationalTableField = 9 := by
  rw [← minimum_rational_table_nine_variables.trdeg_eq, trdeg_fraction_ring,
    MvPolynomial.trdeg_of_isDomain]
  simp







end FourCubes.Minimum
end

section

namespace FourCubes.Minimum

open MvPolynomial

















/-- For the source dimensions used in the lower bound, a dominant
component gives a finite extension of the actual table field. -/
private theorem minimum_dominant_branch_embedding_finite {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0)) :
    letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
    FiniteDimensional minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) := by
  let i := minimumDominantBranchEmbedding a P hdom
  exact @fractionRing_finite_of_trdeg_le ℚ minimumRationalTableField (MinimumBranchCoordinateRing P)
    _ _ _ _ _ _ _ i.toRingHom.toAlgebra (IsScalarTower.of_algHom i)
    9 minimum_rational_table_trdeg (minimum_branch_component_trdeg_le P hsize)

private theorem minimum_dominant_branch_embedding_mk {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) (Q : MinimumTableAmbientRing) :
    minimumDominantBranchEmbedding a P hdom
      (minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
        (Ideal.Quotient.mk minimumTableIdeal Q))) =
      algebraMap (MinimumBranchCoordinateRing P) (FractionRing (MinimumBranchCoordinateRing P))
        (Ideal.Quotient.mk P (aeval a Q)) := by
  unfold minimumDominantBranchEmbedding
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl









end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial

/-- An algebraic equation with nonzero constant coefficient yields a
nonzero base-ring element divisible by the source element. -/
private theorem exists_base_multiple_of_source {T R : Type*}
    [CommRing T] [IsDomain T] [CommRing R] [IsDomain R]
    (g : T →+* R) (f : FractionRing T →+* FractionRing R)
    (hf : ∀ t, f (algebraMap T (FractionRing T) t) = algebraMap R (FractionRing R) (g t))
    (x : R) (p : Polynomial (FractionRing T)) (hp₀ : p.coeff 0 ≠ 0)
    (hp : p.eval₂ f (algebraMap R (FractionRing R) x) = 0) :
    ∃ t : T, t ≠ 0 ∧ ∃ r : R, g t = x*r := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors T) p
  let i := algebraMap T (FractionRing T)
  let j := algebraMap R (FractionRing R)
  obtain ⟨c,hc,hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors T) p
  have hc₀ : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hci : i c ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective T _)).mpr hc₀
  change Q.map i = c • p at hQ
  rw [← algebraMap_smul (FractionRing T) c p, Polynomial.smul_eq_C_mul] at hQ
  have hcoeff : Q.coeff 0 ≠ 0 := by
    have h := congrArg (fun q : Polynomial (FractionRing T) => q.coeff 0) hQ
    simp only [Polynomial.coeff_map,Polynomial.coeff_C_mul] at h
    intro hz
    rw [hz,map_zero] at h
    exact mul_ne_zero hci hp₀ h.symm
  have hvanish : Q.eval₂ g x = 0 := by
    apply IsFractionRing.injective R (FractionRing R)
    have h := congrArg (Polynomial.eval₂RingHom f (j x)) hQ
    change (Q.map i).eval₂ f (j x) = (Polynomial.C (i c) * p).eval₂ f (j x) at h
    have he : f.comp i = j.comp g := RingHom.ext hf
    rw [Polynomial.eval₂_map,he,← Polynomial.eval₂_map g j (j x),
      Polynomial.eval₂_at_apply,← Polynomial.eval₂_eq_eval_map,
      Polynomial.eval₂_mul, hp,mul_zero] at h
    exact h.trans (map_zero j).symm
  obtain ⟨q,hq⟩ := (Polynomial.X_dvd_sub_C (p := Q))
  have h := congrArg (Polynomial.eval₂RingHom g x) hq
  change (Q - Polynomial.C (Q.coeff 0)).eval₂ g x = (Polynomial.X * q).eval₂ g x at h
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,
    hvanish,zero_sub] at h
  refine ⟨Q.coeff 0,hcoeff,-(q.eval₂ g x),?_⟩
  rw [mul_neg,← h,neg_neg]

set_option maxHeartbeats 800000 in
/-- A nonzero denominator in a dominant component is nonzero at every
component point lying over a specified nonempty principal open of
the target. -/
theorem _root_.solution {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0))
    (d : MvPolynomial (Fin n) ℚ) (hd : d ∉ P) :
    ∃ D : MinimumTableAmbientRing, D ∉ minimumTableIdeal ∧
      ∀ t : Fin n → ℚ, P ≤ RingHom.ker (eval t) →
        (aeval a D).eval t ≠ 0 → d.eval t ≠ 0 := by
  let R := MinimumBranchCoordinateRing P
  let F := FractionRing R
  let i := algebraMap R F
  let S := ↥minimumRationalTableField
  let emb := minimumDominantBranchEmbedding a P hdom
  let e := minimumTableCoordinateFunctionField
  letI := emb.toRingHom.toAlgebra
  letI : FiniteDimensional S F := minimum_dominant_branch_embedding_finite a P hdom hsize
  let q := Ideal.Quotient.mk P
  let g : MinimumTableCoordinateRing →+* R :=
    (Ideal.quotientMapₐ P (aeval a) hdom.ge).toRingHom
  let f := emb.toRingHom.comp e.toRingHom
  have hf (t : MinimumTableCoordinateRing) :
      f (algebraMap _ (FractionRing MinimumTableCoordinateRing) t) = i (g t) := by
    obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact minimum_dominant_branch_embedding_mk a P hdom Q
  let x := i (q d)
  have hx : x ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective R F)).mpr
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let p := (minpoly S x).map e.symm.toRingHom
  have hInt : IsIntegral S x := IsIntegral.of_finite S x
  have hp₀ : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff _ e.symm.injective).mpr (minpoly.coeff_zero_ne_zero hInt hx)
  have hcomp : f.comp e.symm.toRingHom = emb.toRingHom := by
    apply RingHom.ext
    intro s
    change emb (e (e.symm s)) = emb s
    rw [e.apply_symm_apply]
  have hp : p.eval₂ f x = 0 := by
    rw [Polynomial.eval₂_map,hcomp]
    exact minpoly.aeval S x
  obtain ⟨D,hD,v,hv⟩ := exists_base_multiple_of_source g f hf (q d) p hp₀ hp
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective D
  obtain ⟨V,rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨Q,fun h => hD (Ideal.Quotient.eq_zero_iff_mem.mpr h),fun t ht hQt hdt => ?_⟩
  have hbranch : aeval a Q - d*V ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (aeval a Q - d*V) = 0
    rw [map_sub,map_mul]
    exact sub_eq_zero.mpr hv
  have h := ht hbranch
  change (aeval a Q - d*V).eval t = 0 at h
  rw [map_sub,map_mul,hdt,zero_mul,sub_zero] at h
  exact hQt h







end FourCubes.Minimum

end
