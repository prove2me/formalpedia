-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_exceptional_exact_over
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:38:13.83899+00:00
-- url     : https://prove2.me/submissions/4eff7ab8-96fc-4e9b-bd64-8377745ad77e

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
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
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Theorems.hex_b4.hex_6b.Thm_FourCubes_Minimum_minimum_base_pencil_nonzero_coefficient
import Theorems.hex_71.hex_80.Thm_FourCubes_Minimum_minimum_test_exceptional_lower

set_option autoImplicit false


section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial



























private theorem minimumTestH_mul_L : minimumTestH.scale (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = cubic minimumTestV := by
  apply Quadruple.ext
  · exact (minimumTestL_dvd_cubic 0).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 1).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 2).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 3).choose_spec.symm



private theorem test_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (Q : Quadruple R) :
    (Q.scale s).map f = (Q.map f).scale (f s) := by
  apply Quadruple.ext <;> simp [Quadruple.scale, Quadruple.map]







section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)











private theorem minimumSelectPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (r : MinimumGcdRow) (Q : Quadruple R) :
    (f (minimumSelectPair ω r Q).1, f (minimumSelectPair ω r Q).2) =
      minimumSelectPair (f ω) r (Q.map f) := by
  have h (i : Fin 4) : f (![Q.x, Q.y, Q.z, Q.w] i) =
      ![(Q.map f).x, (Q.map f).y, (Q.map f).z, (Q.map f).w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, map_add, map_mul, h, pairRoot, map_pow]

private theorem minimumSelectPair_scale {R : Type*} [CommRing R] (ω s : R) (r : MinimumGcdRow)
    (Q : Quadruple R) :
    minimumSelectPair ω r (Q.scale s) =
      (s*(minimumSelectPair ω r Q).1, s*(minimumSelectPair ω r Q).2) := by
  have h (i : Fin 4) : ![(Q.scale s).x, (Q.scale s).y, (Q.scale s).z, (Q.scale s).w] i =
      s * ![Q.x, Q.y, Q.z, Q.w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, h]
  apply Prod.ext <;> dsimp only <;> ring









end ShiftedCoordinates

section ExceptionalPencils



private theorem exceptionalPencilMap_L (i : Fin 6) (v : Triple p2m_FourCubes_MinimumTestFamily_E) :
    exceptionalPencilMap i v (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = Polynomial.X := by
  unfold minimumTestL
  rw [map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [exceptionalPencilMap, eval₂Hom_X', if_true]
  have he : (∏ j ∈ Finset.univ.erase i, (if j = i then Polynomial.X else 1 : Polynomial p2m_FourCubes_MinimumTestFamily_E)) = 1 :=
    Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  rw [he, one_mul]

private theorem exceptionalPencilMap_VCoord (i : Fin 6) (v : Triple p2m_FourCubes_MinimumTestFamily_E) (k : Fin 3) :
    exceptionalPencilMap i v (minimumTestVCoord k) =
      Polynomial.C (integralBaseCoordinate i k) + Polynomial.X * Polynomial.C (![v.a,v.b,v.c] k) := by
  simp only [minimumTestVCoord, map_add, map_mul, map_sum, map_prod]
  rw [exceptionalPencilMap_L, add_comm]
  simp only [exceptionalPencilMap, eval₂Hom_X', eval₂Hom_C]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
    have he : (∏ j ∈ Finset.univ.erase i, (if j = i then Polynomial.X else 1 : Polynomial p2m_FourCubes_MinimumTestFamily_E)) = 1 :=
      Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    simp [he]
  · intro j _ hj
    simp [hj]
  · simp

/-- On the axial specialization, multiplying each evaluated H-row by X
recovers the corresponding original base-point pencil of cubics. -/
private theorem exceptionalPencilMap_pair (r : Fin 11) (i : Fin 6) (v : Triple p2m_FourCubes_MinimumTestFamily_E) :
    let q := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
    let f := exceptionalPencilMap i v
    (Polynomial.X*f q.1, Polynomial.X*f q.2) = minimumBasePencil r (integralMinimumBasePoint i) v := by
  dsimp only
  let f := exceptionalPencilMap i v
  let ω : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E := C QuadraticAlgebra.omega
  have hfω : f ω = Polynomial.C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E) := eval₂Hom_C _ _ _
  have h := congrArg (Quadruple.map f) minimumTestH_mul_L
  rw [test_scale_map f, exceptionalPencilMap_L, test_cubic_map f] at h
  change (minimumTestH.map f).scale Polynomial.X =
    cubic ⟨f (minimumTestVCoord 0), f (minimumTestVCoord 1), f (minimumTestVCoord 2)⟩ at h
  simp only [f, exceptionalPencilMap_VCoord] at h
  have hp := congrArg (minimumSelectPair (Polynomial.C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E))
    (minimumGcdRow r)) h
  rw [minimumSelectPair_scale] at hp
  have he := minimumSelectPair_map f ω (minimumGcdRow r) minimumTestH
  rw [hfω] at he
  rw [← he] at hp
  exact hp



end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)





























private theorem minimumTestRow_map (r : Fin 11) :
    let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
    (map f p.1, map f p.2) = minimumTestRow f r := by
  have h := minimumSelectPair_map (map f : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* MvPolynomial TestVariable K)
    (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
  simpa only [map_C, minimumTestRow, minimumTestHOver] using h



private theorem exceptionalPencilOver_map (i : Fin 6) (v : Triple p2m_FourCubes_MinimumTestFamily_E) :
    (exceptionalPencilOver f i v).comp (map f) =
      (Polynomial.mapRingHom f).comp (exceptionalPencilMap i v) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [exceptionalPencilOver, exceptionalPencilMap, eval₂Hom_C]
  · intro k
    rcases k with k | (k | k)
    · by_cases hk : k = i <;> simp [exceptionalPencilOver, exceptionalPencilMap, eval₂Hom_X', hk]
    · by_cases hk : k = i <;> simp [exceptionalPencilOver, exceptionalPencilMap, eval₂Hom_X', hk]
    · simp [exceptionalPencilOver, exceptionalPencilMap, eval₂Hom_X']

private theorem exceptionalPencilOver_pair (r : Fin 11) (i : Fin 6) (v : Triple p2m_FourCubes_MinimumTestFamily_E) :
    let q := minimumTestRow f r
    let h := exceptionalPencilOver f i v
    let p := minimumBasePencil r (integralMinimumBasePoint i) v
    (Polynomial.X*h q.1, Polynomial.X*h q.2) = (p.1.map f, p.2.map f) := by
  dsimp only
  rw [← minimumTestRow_map f r]
  have h (q : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :
      exceptionalPencilOver f i v (map f q) = (exceptionalPencilMap i v q).map f :=
    DFunLike.congr_fun (exceptionalPencilOver_map f i v) q
  simp only [h, ← Polynomial.map_X f, ← Polynomial.map_mul]
  exact congrArg (fun q : Polynomial p2m_FourCubes_MinimumTestFamily_E × Polynomial p2m_FourCubes_MinimumTestFamily_E => (q.1.map f, q.2.map f))
    (exceptionalPencilMap_pair r i v)

/-- The exceptional multiplicities also hold after extension of
coefficients from the Eisenstein integers to a field. -/
theorem _root_.solution (hf : Function.Injective f) (r : Fin 11) (i : Fin 6) :
    let q := minimumTestRow f r
    ((X (.inl i) ∣ q.1 ∧ X (.inl i) ∣ q.2) ↔ (minimumGcdRow r).doublePoint = some i) ∧
      ¬ ((X (.inl i))^2 ∣ q.1 ∧ (X (.inl i))^2 ∣ q.2) := by
  let q := minimumTestRow f r
  let n := if (minimumGcdRow r).doublePoint = some i then 2 else 1
  have upper : ¬ ((X (.inl i))^n ∣ q.1 ∧ (X (.inl i))^n ∣ q.2) := by
    obtain ⟨v,hv⟩ := minimum_base_pencil_nonzero_coefficient r i
    let h := exceptionalPencilOver f i v
    let p := minimumBasePencil r (integralMinimumBasePoint i) v
    have he : h (X (.inl i)) = Polynomial.X := by simp [h, exceptionalPencilOver, eval₂Hom_X']
    rintro ⟨ha,hb⟩
    have ha' := map_dvd h ha
    have hb' := map_dvd h hb
    rw [map_pow, he] at ha' hb'
    have hpair : (Polynomial.X*h q.1, Polynomial.X*h q.2) = (p.1.map f, p.2.map f) :=
      exceptionalPencilOver_pair f r i v
    have hpow {a b : Polynomial K} (hab : Polynomial.X*a = b) (hd : Polynomial.X^n ∣ a) :
        b.coeff n = 0 := by
      have hdiv : Polynomial.X^(n+1) ∣ b := by
        rw [← hab, pow_succ', mul_dvd_mul_iff_left Polynomial.X_ne_zero]
        exact hd
      exact Polynomial.X_pow_dvd_iff.mp hdiv n (Nat.lt_succ_self n)
    have hA := hpow (congrArg Prod.fst hpair) ha'
    have hB := hpow (congrArg Prod.snd hpair) hb'
    rw [Polynomial.coeff_map] at hA hB
    exact hv (Prod.ext (hf (hA.trans (map_zero f).symm)) (hf (hB.trans (map_zero f).symm)))
  constructor
  · refine ⟨fun hd => ?_, fun hi => ?_⟩
    · by_contra hi
      exact upper (by simpa only [n, hi, if_false, pow_one] using hd)
    · obtain ⟨ha,hb⟩ := minimum_test_exceptional_lower r i hi
      rw [← minimumTestRow_map f r]
      exact ⟨by simpa only [map_X] using map_dvd (map f) ha,
        by simpa only [map_X] using map_dvd (map f) hb⟩
  · by_cases hi : (minimumGcdRow r).doublePoint = some i
    · simpa only [n, hi, if_true] using upper
    · intro ⟨ha,hb⟩
      have hbase : (X (.inl i) : MvPolynomial TestVariable K) ∣ (X (.inl i))^2 := dvd_pow_self _ (by decide)
      exact upper (by simpa only [n, hi, if_false, pow_one] using
        (And.intro (hbase.trans ha) (hbase.trans hb)))









































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end
