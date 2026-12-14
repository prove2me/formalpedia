-- Prove2me | Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
-- name    : FourCubesMinimum_FourCubes_MinimumTestFamily
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:31:51.814709+00:00
-- url     : https://prove2.me/theorems/35bfdd88-8661-53df-87b4-035ab5f24ef3
-- title:
--   Polynomial test family and shifted coordinates
-- statement:
--   Defines L as the product of the six exceptional variables, the three cleared shifted coordinates V, and the polynomial four-cube test quadruple H obtained from the auxiliary cubic divided by L. Includes the identities that justify this division, the prescribed base input, chart substitutions, the field of coefficients in the exceptional and conjugate variables, and the ordinary-variable transformation used in the arithmetic test family.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumTestFamily.lean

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

set_option autoImplicit false


namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial

 abbrev p2m_FourCubes_MinimumTestFamily_E := Eisenstein.IntegerRing

/-- The common denominator of the three shifted coordinates. -/
noncomputable def minimumTestL (R : Type*) [CommRing R] : MvPolynomial TestVariable R :=
  ∏ i : Fin 6, X (.inl i)

 def integralBaseCoordinate (j : Fin 6) : Fin 3 → p2m_FourCubes_MinimumTestFamily_E :=
  let b := integralMinimumBasePoint j
  ![b.a,b.b,b.c]

 noncomputable def minimumTestVCoord (k : Fin 3) : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E :=
  minimumTestL p2m_FourCubes_MinimumTestFamily_E * X (.inr (.inr k)) +
    ∑ j : Fin 6, (∏ l ∈ Finset.univ.erase j, X (.inl l)) * X (.inr (.inl j)) *
      C (integralBaseCoordinate j k)

/-- The cleared triple V of §2 in the independent Eisenstein variables. -/
noncomputable def minimumTestV : Triple (MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :=
  ⟨minimumTestVCoord 0, minimumTestVCoord 1, minimumTestVCoord 2⟩

 theorem test_cubic_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Triple R) :
    (cubic v).map f = cubic ⟨f v.a, f v.b, f v.c⟩ := by
  apply Quadruple.ext <;> simp [Quadruple.map, cubic, map_ofNat]

 theorem test_cubic_scale {R : Type*} [CommRing R] (s : R) (v : Triple R) :
    cubic ⟨s*v.a, s*v.b, s*v.c⟩ = (cubic v).scale (s^3) := by
  apply Quadruple.ext <;> simp [cubic, Quadruple.scale] <;> ring

 theorem integral_base_point_cubic_zero :
    ∀ i : Fin 6, cubic (integralMinimumBasePoint i) = Quadruple.mk 0 0 0 0 := by
  intro i
  fin_cases i <;> exact rfl

 theorem minimumTestV_mod_e {S : Type*} [CommRing S] (i : Fin 6)
    (q : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* S) (hq : q (X (.inl i)) = 0) :
    let b := integralMinimumBasePoint i
    let s := q ((∏ l ∈ Finset.univ.erase i, X (.inl l)) * X (.inr (.inl i)))
    (⟨q minimumTestV.a, q minimumTestV.b, q minimumTestV.c⟩ : Triple S) =
      ⟨s*q (C b.a), s*q (C b.b), s*q (C b.c)⟩ := by
  dsimp only
  have hL : q (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = 0 := by
    rw [minimumTestL, map_prod]
    exact Finset.prod_eq_zero (f := fun j => q (X (.inl j))) (Finset.mem_univ i) hq
  have h (k : Fin 3) : q (minimumTestVCoord k) =
      q ((∏ l ∈ Finset.univ.erase i, X (.inl l)) * X (.inr (.inl i))) *
        q (C (integralBaseCoordinate i k)) := by
    simp only [minimumTestVCoord, map_add, map_sum, map_mul, hL, zero_mul, zero_add]
    apply Finset.sum_eq_single i
    · intro j _ hj
      have hz : q (∏ l ∈ Finset.univ.erase j, X (.inl l)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (f := fun l => q (X (.inl l)))
          (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) hq
      rw [hz, zero_mul, zero_mul]
    · simp
  rw [Triple.mk.injEq]
  exact ⟨h 0, h 1, h 2⟩

 theorem cubic_scaled_base_point_zero {R : Type*} [CommRing R]
    (f : p2m_FourCubes_MinimumTestFamily_E →+* R) (i : Fin 6) (s : R) :
    let b := integralMinimumBasePoint i
    cubic ⟨s*f b.a, s*f b.b, s*f b.c⟩ = Quadruple.mk 0 0 0 0 := by
  dsimp only
  let b := integralMinimumBasePoint i
  let v : Triple R := ⟨f b.a, f b.b, f b.c⟩
  refine (test_cubic_scale s v).trans ?_
  have h : (cubic b).map f = cubic v := test_cubic_map f b
  rw [← h, show cubic b = _ from integral_base_point_cubic_zero i]
  simp [Quadruple.map, Quadruple.scale]

 theorem minimumTestV_cubic_mod_e {S : Type*} [CommRing S] (i : Fin 6)
    (q : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* S) (hq : q (X (.inl i)) = 0) :
    (cubic minimumTestV).map q = Quadruple.mk 0 0 0 0 := by
  let s := q ((∏ l ∈ Finset.univ.erase i, X (.inl l)) * X (.inr (.inl i)))
  have h := test_cubic_map q minimumTestV
  have hv : (⟨q minimumTestV.a, q minimumTestV.b, q minimumTestV.c⟩ : Triple S) =
      ⟨s*q (C (integralMinimumBasePoint i).a), s*q (C (integralMinimumBasePoint i).b),
        s*q (C (integralMinimumBasePoint i).c)⟩ := minimumTestV_mod_e i q hq
  exact h.trans ((congrArg cubic hv).trans (cubic_scaled_base_point_zero (q.comp C) i s))

/-- In each coordinate of F(V), the six independent exceptional variables
divide the polynomial simultaneously. -/
theorem minimumTestL_dvd_cubic :
    ∀ coord : Fin 4,
      minimumTestL p2m_FourCubes_MinimumTestFamily_E ∣ ![(cubic minimumTestV).x, (cubic minimumTestV).y,
        (cubic minimumTestV).z, (cubic minimumTestV).w] coord := by
  intro coord
  apply Fintype.prod_dvd_of_isRelPrime
  · intro i j hij
    have hp : Prime (X (.inl i) : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) := X_prime
    exact hp.irreducible.isRelPrime_iff_not_dvd.mpr (fun h => hij (Sum.inl.inj (X_dvd_X.mp h)))
  · intro i
    let I : Ideal (MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) := Ideal.span {X (.inl i)}
    let q := Ideal.Quotient.mk I
    have hq : q (X (.inl i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := minimumTestV_cubic_mod_e (S := MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E ⧸ I) i q hq
    fin_cases coord
    · exact congrArg Quadruple.x h
    · exact congrArg Quadruple.y h
    · exact congrArg Quadruple.z h
    · exact congrArg Quadruple.w h

/-- The polynomial test family H = F(V)/L over the Eisenstein integers in
the independent variables. -/
noncomputable def minimumTestH : Quadruple (MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :=
  ⟨(minimumTestL_dvd_cubic 0).choose, (minimumTestL_dvd_cubic 1).choose,
    (minimumTestL_dvd_cubic 2).choose, (minimumTestL_dvd_cubic 3).choose⟩







/-- The test point s₀, with eᵢ = 1, yᵢ = 0 and Z = (1,-1,-1). -/
def minimumTestBaseInput : TestVariable → p2m_FourCubes_MinimumTestFamily_E
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr k) => ![1,-1,-1] k





section ShiftedCoordinates

 noncomputable def testChartShift {F : Type*} [Field F]
    (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F) (k : Fin 3) : F :=
  ∑ j : Fin 6, y j * g (integralBaseCoordinate j k) / e j

 noncomputable def testChartWith {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F) :
    MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* MvPolynomial (Fin 3) F :=
  eval₂Hom (C.comp g) fun
    | .inl j => C (e j)
    | .inr (.inl j) => C (y j)
    | .inr (.inr k) => X k - C (testChartShift g e y k)

/-- Coefficient field keeping the twelve e and y coordinates independent. -/
abbrev MinimumTestCoefficients := FractionRing (MvPolynomial (Fin 6 ⊕ Fin 6) p2m_FourCubes_MinimumTestFamily_E)

 abbrev TestK := MinimumTestCoefficients

 noncomputable def testCoeff : MvPolynomial (Fin 6 ⊕ Fin 6) p2m_FourCubes_MinimumTestFamily_E →+* TestK :=
  algebraMap _ _

 noncomputable def testE (j : Fin 6) : TestK := testCoeff (X (.inl j))

 noncomputable def testY (j : Fin 6) : TestK := testCoeff (X (.inr j))

 noncomputable def testScalar : p2m_FourCubes_MinimumTestFamily_E →+* TestK := testCoeff.comp C









/-- Regard e and y as coefficients and take U as the independent triple.
Substitute Z = U − ∑ bᵢ yᵢ/eᵢ. -/
noncomputable def minimumTestToShifted :
    MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* MvPolynomial (Fin 3) MinimumTestCoefficients :=
  testChartWith testScalar testE testY

 def testSplitVariables : TestVariable ≃ Fin 3 ⊕ (Fin 6 ⊕ Fin 6) :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumComm _ _)



 noncomputable def testLValue : TestK := ∏ j : Fin 6, testE j



variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)























end ShiftedCoordinates

section ExceptionalPencils

 noncomputable def exceptionalPencilMap (i : Fin 6) (v : Triple p2m_FourCubes_MinimumTestFamily_E) :
    MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* Polynomial p2m_FourCubes_MinimumTestFamily_E :=
  eval₂Hom Polynomial.C fun
    | .inl j => if j = i then Polynomial.X else 1
    | .inr (.inl j) => if j = i then 1 else 0
    | .inr (.inr k) => Polynomial.C (![v.a,v.b,v.c] k)









end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)

 theorem field_eisenstein (p : Eisenstein ℤ) :
    f (⟨p.re,p.im⟩ : p2m_FourCubes_MinimumTestFamily_E) = eisensteinValue (f QuadraticAlgebra.omega) p := by
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  change f ((p.re : p2m_FourCubes_MinimumTestFamily_E) + (p.im : p2m_FourCubes_MinimumTestFamily_E) * QuadraticAlgebra.omega) = _
  simp [eisensteinValue]





 theorem basePointIntegral_eq (i : Fin 6) :
    mapTriple f (integralMinimumBasePoint i) = minimumBasePointValue (f QuadraticAlgebra.omega) i := by
  unfold mapTriple integralMinimumBasePoint minimumBasePointValue
  simp only [field_eisenstein]

 theorem baseCoordinateIntegral_eq (i : Fin 6) (k : Fin 3) :
    f (integralBaseCoordinate i k) = basePointCoordinate (f QuadraticAlgebra.omega) i k := by
  have h := basePointIntegral_eq f i
  fin_cases k
  · exact congrArg Triple.a h
  · exact congrArg Triple.b h
  · exact congrArg Triple.c h

/-- The test family after extension of coefficients to a field. -/
noncomputable def minimumTestHOver : Quadruple (MvPolynomial TestVariable K) :=
  minimumTestH.map (map f)

/-- The two selected polynomials of a test row over the coefficient field. -/
noncomputable def minimumTestRow (r : Fin 11) :
    MvPolynomial TestVariable K × MvPolynomial TestVariable K :=
  minimumSelectPair (C (f QuadraticAlgebra.omega)) (minimumGcdRow r) (minimumTestHOver f)

















 noncomputable def exceptionalPencilOver (i : Fin 6) (v : Triple p2m_FourCubes_MinimumTestFamily_E) :
    MvPolynomial TestVariable K →+* Polynomial K :=
  eval₂Hom Polynomial.C fun
    | .inl j => if j = i then Polynomial.X else 1
    | .inr (.inl j) => if j = i then 1 else 0
    | .inr (.inr k) => Polynomial.C (f (![v.a,v.b,v.c] k))







 abbrev TestParameterRing (K : Type*) [CommRing K] :=
  MvPolynomial (Fin 6 ⊕ Fin 6) K

 noncomputable def testSplit (K : Type*) [CommRing K] :
    MvPolynomial TestVariable K ≃+* MvPolynomial (Fin 3) (TestParameterRing K) :=
  (renameEquiv K testSplitVariables).toRingEquiv.trans
    (sumRingEquiv K (Fin 3) (Fin 6 ⊕ Fin 6))

 noncomputable def fieldChart {F : Type*} [Field F] (j : TestParameterRing K →+* F) :
    MvPolynomial TestVariable K →+* MvPolynomial (Fin 3) F :=
  let c := j.comp C
  let e := fun n => j (X (.inl n))
  let y := fun n => j (X (.inr n))
  eval₂Hom (C.comp c) fun
    | .inl n => C (e n)
    | .inr (.inl n) => C (y n)
    | .inr (.inr k) => X k - C (testChartShift (c.comp f) e y k)





 theorem fieldChart_split {F : Type*} [Field F] (j : TestParameterRing K →+* F) :
    let shift : MvPolynomial (Fin 3) F →+* MvPolynomial (Fin 3) F :=
      eval₂Hom C fun k => X k - C (testChartShift ((j.comp C).comp f)
        (fun n => j (X (.inl n))) (fun n => j (X (.inr n))) k)
    fieldChart f j = shift.comp ((map j).comp (testSplit K).toRingHom) := by
  dsimp only
  apply MvPolynomial.ringHom_ext
  · intro a
    change fieldChart f j (C a) =
      eval₂Hom C _ (map j (sumRingEquiv K _ _ (rename testSplitVariables (C a))))
    simp [fieldChart, eval₂Hom_C, sumRingEquiv_C]
  · intro i
    change fieldChart f j (X i) =
      eval₂Hom C _ (map j (sumRingEquiv K _ _ (rename testSplitVariables (X i))))
    rcases i with i | (i | i) <;>
      simp [fieldChart, testSplitVariables, sumRingEquiv_X_inl, sumRingEquiv_X_inr, eval₂Hom_X']









/-- The eleven polynomial gcd candidates of the fifteen-variable test
family, in the order of the manuscript. -/
noncomputable def minimumTestCanonicalGcd (r : Fin 11) : MvPolynomial TestVariable K :=
  match (minimumGcdRow r).linePair with
  | some (i,j) => minimumLinePolynomial (f QuadraticAlgebra.omega) i j
  | none => match (minimumGcdRow r).doublePoint with
    | some i => X (.inl i)
    | none => 1











/-- The correspondence between the row order in §2 and the cotangent
table ordered by exceptional points and then by joining lines in §3. -/
def minimumTestCotangentIndex : Fin 11 → Fin 6 ⊕ Fin 5 :=
  ![.inr 0,.inl 3,.inl 2,.inr 2,.inr 3,.inl 0,.inr 4,.inl 1,.inr 1,.inl 5,.inl 4]

theorem minimumTestCotangentIndex_bijective : Function.Bijective minimumTestCotangentIndex := by decide

theorem minimum_test_canonical_eq_cotangent_table {F : Type*} [Field F] [Algebra K F]
    (includePoly : MvPolynomial TestVariable K →ₐ[K] F) (hinj : Function.Injective includePoly)
    (r : Fin 11) :
    minimumTestCanonicalGcd f r =
      (minimumCotangentTable (f QuadraticAlgebra.omega) includePoly hinj
        (minimumTestCotangentIndex r) : MvPolynomial TestVariable K) := by
  fin_cases r <;> rfl

/-- The six e's, the six y's and the three U's give independent
coordinates in the function field. The shifted chart reduces this
to independence of the original polynomial variables. -/
theorem minimum_shifted_variables_independent :
    let A := MvPolynomial TestVariable K
    let F := FractionRing A
    let inc := IsScalarTower.toAlgHom K A F
    AlgebraicIndependent K (fun i : TestVariable => match i with
      | .inl j => inc (X (.inl j))
      | .inr (.inl j) => inc (X (.inr (.inl j)))
      | .inr (.inr k) => minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k) := by
  dsimp only
  let A := MvPolynomial TestVariable K
  let F := FractionRing A
  let inc := IsScalarTower.toAlgHom K A F
  let R := TestParameterRing K
  let Q := FractionRing R
  let j : R →+* Q := algebraMap R Q
  let B := MvPolynomial (Fin 3) Q
  let q := fieldChart f j
  let b : B →+* FractionRing B := algebraMap B (FractionRing B)
  let eqChart := (map j).comp (testSplit K).toRingHom
  have hj : Function.Injective j := IsFractionRing.injective R Q
  have heqChart : Function.Injective eqChart := (map_injective j hj).comp (testSplit K).injective
  let shiftValue := testChartShift ((j.comp C).comp f)
    (fun n => j (X (.inl n))) (fun n => j (X (.inr n)))
  let shift : B →+* B := eval₂Hom C (fun k => X k-C (shiftValue k))
  let unshift : B →+* B := eval₂Hom C (fun k => X k+C (shiftValue k))
  have shiftC (a : Q) : shift (C a) = C a := eval₂Hom_C _ _ _
  have unshiftC (a : Q) : unshift (C a) = C a := eval₂Hom_C _ _ _
  have shiftX (k : Fin 3) : shift (X k) = X k-C (shiftValue k) := eval₂Hom_X' _ _ _
  have unshiftX (k : Fin 3) : unshift (X k) = X k+C (shiftValue k) := eval₂Hom_X' _ _ _
  have hinv : unshift.comp shift = RingHom.id B := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, shiftC, unshiftC, RingHom.id_apply]
    · intro k
      rw [RingHom.comp_apply, shiftX, map_sub, unshiftX, unshiftC, RingHom.id_apply, add_sub_cancel_right]
  have hq : Function.Injective q := by
    rw [show q = shift.comp eqChart from fieldChart_split f j]
    exact (show Function.LeftInverse unshift shift from DFunLike.congr_fun hinv).injective.comp heqChart
  have hb : Function.Injective b := IsFractionRing.injective B (FractionRing B)
  let emb : A →+* FractionRing B := b.comp q
  have hemb : Function.Injective emb := hb.comp hq
  let ψ : F →+* FractionRing B := IsFractionRing.lift (K := F) hemb
  have heval (p : A) : ψ (inc p) = b (q p) :=
    IsFractionRing.lift_algebraMap hemb p
  let x : TestVariable → F := fun i => match i with
    | .inl l => inc (X (.inl l))
    | .inr (.inl l) => inc (X (.inr (.inl l)))
    | .inr (.inr k) => minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k
  have hshift (k : Fin 3) : ψ (minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k) = b (X k) := by
    have hscalar (a : K) : ψ (algebraMap K F a) = b (q (C a)) := heval (C a)
    let c : Q →+* FractionRing B := b.comp C
    have hs : shiftValue k =
        ∑ i : Fin 6, j (C (basePointCoordinate (f QuadraticAlgebra.omega) i k)) *
          j (X (.inr i)) / j (X (.inl i)) := by
      unfold shiftValue testChartShift
      apply Finset.sum_congr rfl
      intro i _
      rw [RingHom.comp_apply, RingHom.comp_apply, baseCoordinateIntegral_eq f, mul_comm]
    simp only [minimumShiftedCoordinate, map_add, map_sum, map_mul, map_div₀, heval,
      hscalar, q, fieldChart, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply, map_sub]
    change b (X k) - c (shiftValue k) +
      ∑ i : Fin 6, c (j (C (basePointCoordinate (f QuadraticAlgebra.omega) i k))) *
        c (j (X (.inr i))) / c (j (X (.inl i))) = b (X k)
    simp only [← map_mul c, ← map_div₀ c, ← map_sum, ← hs, sub_add_cancel]
  have hcomp : ψ.comp (aeval x).toRingHom = b.comp eqChart := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ψ (aeval x (C a)) = b (map j (sumRingEquiv K _ _ (rename testSplitVariables (C a))))
      rw [aeval_C, show ψ (algebraMap K F a) = b (q (C a)) from heval (C a)]
      simp [q, fieldChart]
    · intro i
      change ψ (aeval x (X i)) = b (map j (sumRingEquiv K _ _ (rename testSplitVariables (X i))))
      rw [aeval_X]
      rcases i with i | (i | k)
      · change ψ (inc (X (.inl i))) = _
        rw [heval]
        simp [q, fieldChart, testSplitVariables, sumRingEquiv_X_inr]
      · change ψ (inc (X (.inr (.inl i)))) = _
        rw [heval]
        simp [q, fieldChart, testSplitVariables, sumRingEquiv_X_inr]
      · change ψ (minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k) = _
        rw [hshift]
        simp [testSplitVariables, sumRingEquiv_X_inl]
  change AlgebraicIndependent K x
  rw [algebraicIndependent_iff_injective_aeval]
  exact Function.Injective.of_comp (f := ψ) (show Function.Injective (ψ.comp (aeval x).toRingHom) from
    hcomp.symm ▸ hb.comp heqChart)

end CoefficientField

section OrdinaryCoordinates

 def conjugateSlot : Equiv.Perm (Fin 6) :=
  ⟨![1,0,3,2,5,4], ![1,0,3,2,5,4], by decide, by decide⟩

def ordinaryRealSlot : Fin 6 → Fin 6 := ![0,0,2,2,4,4]

def ordinaryImaginarySlot : Fin 6 → Fin 6 := ![1,1,3,3,5,5]

def ordinaryPairRoot {R : Type*} [Monoid R] (ω : R) : Fin 6 → R :=
  ![ω,ω^2,ω,ω^2,ω,ω^2]

 noncomputable def ordinaryPair {R σ : Type*} [CommRing R] (ω : R)
    (x : Fin 6 → MvPolynomial σ R) (i : Fin 6) : MvPolynomial σ R :=
  x (ordinaryRealSlot i) + C (ordinaryPairRoot ω i)*x (ordinaryImaginarySlot i)

/-- Replace the adjacent e and y variables by conjugate coordinates in
the basis 1, ω. The Z variables are unchanged. -/
noncomputable def minimumOrdinarySubstitution {R : Type*} [CommRing R] (ω : R) :
    MvPolynomial TestVariable R →+* MvPolynomial TestVariable R :=
  eval₂Hom C fun
    | .inl i => ordinaryPair ω (fun j => X (.inl j)) i
    | .inr (.inl i) => ordinaryPair ω (fun j => X (.inr (.inl j))) i
    | .inr (.inr k) => X (.inr (.inr k))

theorem minimumOrdinarySubstitution_e {R : Type*} [CommRing R] (ω : R) (i : Fin 6) :
    minimumOrdinarySubstitution ω (X (.inl i)) =
      X (.inl (ordinaryRealSlot i)) + C (ordinaryPairRoot ω i)*X (.inl (ordinaryImaginarySlot i)) :=
  eval₂Hom_X' _ _ _

theorem minimumOrdinarySubstitution_y {R : Type*} [CommRing R] (ω : R) (i : Fin 6) :
    minimumOrdinarySubstitution ω (X (.inr (.inl i))) =
      X (.inr (.inl (ordinaryRealSlot i))) +
        C (ordinaryPairRoot ω i)*X (.inr (.inl (ordinaryImaginarySlot i))) :=
  eval₂Hom_X' _ _ _

theorem minimumOrdinarySubstitution_z {R : Type*} [CommRing R] (ω : R) (i : Fin 3) :
    minimumOrdinarySubstitution ω (X (.inr (.inr i))) = X (.inr (.inr i)) :=
  eval₂Hom_X' _ _ _

 noncomputable abbrev ordinarySub := minimumOrdinarySubstitution (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)

 noncomputable abbrev coefficientConj := map (σ := TestVariable) (starRingEnd p2m_FourCubes_MinimumTestFamily_E)

 theorem ordinaryPair_conjugate (x : Fin 6 → MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E)
    (hx : ∀ i, coefficientConj (x i) = x i) (i : Fin 6) :
    coefficientConj (ordinaryPair QuadraticAlgebra.omega x i) =
      ordinaryPair QuadraticAlgebra.omega x (conjugateSlot i) := by
  have hreal : ∀ j, ordinaryRealSlot (conjugateSlot j) = ordinaryRealSlot j := by decide
  have himag : ∀ j, ordinaryImaginarySlot (conjugateSlot j) = ordinaryImaginarySlot j := by decide
  have hroot : ∀ j, star (ordinaryPairRoot (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E) j) =
      ordinaryPairRoot QuadraticAlgebra.omega (conjugateSlot j) := by decide
  simp only [ordinaryPair, map_add, map_mul, map_C, hx, starRingEnd_apply, hroot, hreal, himag]

 theorem ordinary_e_conjugate (i : Fin 6) :
    coefficientConj (ordinarySub (X (.inl i))) = ordinarySub (X (.inl (conjugateSlot i))) := by
  simpa only [minimumOrdinarySubstitution, eval₂Hom_X'] using
    ordinaryPair_conjugate (fun j => X (.inl j)) (fun j => map_X _ _) i

 theorem ordinary_y_conjugate (i : Fin 6) :
    coefficientConj (ordinarySub (X (.inr (.inl i)))) =
      ordinarySub (X (.inr (.inl (conjugateSlot i)))) := by
  simpa only [minimumOrdinarySubstitution, eval₂Hom_X'] using
    ordinaryPair_conjugate (fun j => X (.inr (.inl j))) (fun j => map_X _ _) i

 theorem ordinary_z_conjugate (k : Fin 3) :
    coefficientConj (ordinarySub (X (.inr (.inr k)))) = ordinarySub (X (.inr (.inr k))) := by
  simp only [minimumOrdinarySubstitution, eval₂Hom_X', map_X]

 theorem ordinary_L_conjugate : coefficientConj (ordinarySub (minimumTestL p2m_FourCubes_MinimumTestFamily_E)) =
    ordinarySub (minimumTestL p2m_FourCubes_MinimumTestFamily_E) := by
  simp only [minimumTestL, map_prod, ordinary_e_conjugate]
  exact Equiv.prod_comp conjugateSlot (fun j => ordinarySub (X (.inl j)))

 theorem ordinary_VCoord_conjugate (k : Fin 3) :
    coefficientConj (ordinarySub (minimumTestVCoord k)) = ordinarySub (minimumTestVCoord k) := by
  have hb : ∀ i k, star (integralBaseCoordinate i k) = integralBaseCoordinate (conjugateSlot i) k := by
    decide
  have hc (a : p2m_FourCubes_MinimumTestFamily_E) : coefficientConj (ordinarySub (C a)) = ordinarySub (C (star a)) := by
    simp only [minimumOrdinarySubstitution, eval₂Hom_C, map_C]
    rfl
  simp only [minimumTestVCoord, map_add, map_mul, ordinary_L_conjugate, ordinary_z_conjugate,
    map_sum, map_prod, ordinary_e_conjugate, ordinary_y_conjugate, hc, hb]
  apply congrArg₂ (· + ·) rfl
  let term (j : Fin 6) := (∏ l ∈ Finset.univ.erase j, ordinarySub (X (.inl l))) *
    ordinarySub (X (.inr (.inl j))) * ordinarySub (C (integralBaseCoordinate j k))
  have hterm (j : Fin 6) : (∏ l ∈ Finset.univ.erase j, ordinarySub (X (.inl (conjugateSlot l)))) *
      ordinarySub (X (.inr (.inl (conjugateSlot j)))) *
        ordinarySub (C (integralBaseCoordinate (conjugateSlot j) k)) = term (conjugateSlot j) := by
    have he : (Finset.univ.erase j).map conjugateSlot.toEmbedding =
        Finset.univ.erase (conjugateSlot j) := by
      rw [Finset.map_erase, Finset.map_univ_equiv]
      rfl
    unfold term
    rw [← he, Finset.prod_map]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp conjugateSlot term

 def ordinaryBaseE : Fin 6 → p2m_FourCubes_MinimumTestFamily_E := ![1,0,1,0,1,0]

 def ordinaryBasePoint : TestVariable → p2m_FourCubes_MinimumTestFamily_E
  | .inl j => ordinaryBaseE j
  | .inr (.inl _) => 0
  | .inr (.inr k) => ![1,-1,-1] k





 noncomputable def integralCoefficients (p : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :
    MvPolynomial TestVariable ℤ :=
  ∑ n ∈ p.support, monomial n (p.coeff n).re

 theorem map_integralCoefficients (p : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) (h : coefficientConj p = p) :
    map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) (integralCoefficients p) = p := by
  have hcoeff (n : TestVariable →₀ ℕ) : ((p.coeff n).re : p2m_FourCubes_MinimumTestFamily_E) = p.coeff n := by
    have hs := congrArg (fun q : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E => q.coeff n) h
    simp only [coeff_map, starRingEnd_apply] at hs
    have hi := congrArg QuadraticAlgebra.im hs
    rw [QuadraticAlgebra.im_star] at hi
    have hz : (p.coeff n).im = 0 := by omega
    exact QuadraticAlgebra.ext (by simp) (by simpa using hz.symm)
  unfold integralCoefficients
  simp only [map_sum, map_monomial]
  change (∑ n ∈ p.support, monomial n (((p.coeff n).re : ℤ) : p2m_FourCubes_MinimumTestFamily_E)) = _
  simp only [hcoeff]
  exact p.as_sum.symm

/-- The common denominator of the shifted coordinates in ordinary variables. -/
noncomputable def minimumTestLOrdinary : MvPolynomial TestVariable ℤ :=
  integralCoefficients (ordinarySub (minimumTestL p2m_FourCubes_MinimumTestFamily_E))

/-- The three integral numerators of the shifted coordinates in ordinary variables. -/
noncomputable def minimumTestVOrdinary (k : Fin 3) : MvPolynomial TestVariable ℤ :=
  integralCoefficients (ordinarySub (minimumTestVCoord k))

theorem minimum_test_ordinary_L_coefficients :
    map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) minimumTestLOrdinary = ordinarySub (minimumTestL p2m_FourCubes_MinimumTestFamily_E) :=
  map_integralCoefficients _ ordinary_L_conjugate



 theorem minimum_test_ordinary_V_coefficients (k : Fin 3) :
    map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) (minimumTestVOrdinary k) = ordinarySub (minimumTestVCoord k) :=
  map_integralCoefficients _ (ordinary_VCoord_conjugate k)

/-- The test family in the fifteen ordinary integer variables from §2. -/
noncomputable def minimumTestHOrdinary : Quadruple (MvPolynomial TestVariable ℤ) :=
  (minimumTestH.map ordinarySub).map integralCoefficients





/-- The Eisenstein test input associated to an ordinary integer input. -/
noncomputable def minimumOrdinaryTestInput (s : TestVariable → ℤ) (i : TestVariable) : p2m_FourCubes_MinimumTestFamily_E :=
  eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)) (ordinarySub (X i))





/-- The ordinary integer point corresponding to eᵢ = 1, yᵢ = 0
and Z = (1, -1, -1). -/
def minimumOrdinaryBaseInput : TestVariable → ℤ
  | .inl i => (![1,0,1,0,1,0] : Fin 6 → ℤ) i
  | .inr (.inl _) => 0
  | .inr (.inr i) => (![1,-1,-1] : Fin 3 → ℤ) i





 noncomputable def ordinaryPairInverse {K σ : Type*} [Field K] (ω : K)
    (x : Fin 6 → MvPolynomial σ K) (i : Fin 6) : MvPolynomial σ K :=
  if i.val % 2 = 0 then
    C (ω-ω^2)⁻¹ * (C ω * x (ordinaryImaginarySlot i) - C (ω^2) * x (ordinaryRealSlot i))
  else C (ω-ω^2)⁻¹ * (x (ordinaryRealSlot i) - x (ordinaryImaginarySlot i))

 noncomputable def ordinarySubstitutionInverse {K : Type*} [Field K] (ω : K) :
    MvPolynomial TestVariable K →+* MvPolynomial TestVariable K :=
  eval₂Hom C fun
    | .inl i => ordinaryPairInverse ω (fun j => X (.inl j)) i
    | .inr (.inl i) => ordinaryPairInverse ω (fun j => X (.inr (.inl j))) i
    | .inr (.inr k) => X (.inr (.inr k))

set_option maxHeartbeats 5000000 in
/-- The ordinary coordinate change is invertible over a field containing
two distinct conjugate roots. -/
noncomputable def minimumOrdinarySubstitutionEquiv {K : Type*} [Field K] (ω : K)
    (hω : ω ≠ ω^2) : MvPolynomial TestVariable K ≃+* MvPolynomial TestVariable K := by
  let B := MvPolynomial TestVariable K
  let forward := minimumOrdinarySubstitution ω
  let inverse := ordinarySubstitutionInverse ω
  let d : B := C (ω-ω^2)⁻¹
  let a : B := C ω
  let b : B := C (ω^2)
  have he : d*(a-b) = 1 := by
    simp only [d, a, b, ← map_sub C, ← map_mul C, inv_mul_cancel₀ (sub_ne_zero.mpr hω), map_one]
  have l₁ (u v : B) : d*(a*(u+b*v)-b*(u+a*v)) = u := by linear_combination u*he
  have l₂ (u v : B) : d*((u+a*v)-(u+b*v)) = v := by linear_combination v*he
  have r₁ (u v : B) : d*(a*v-b*u)+a*(d*(u-v)) = u := by linear_combination u*he
  have r₂ (u v : B) : d*(a*v-b*u)+b*(d*(u-v)) = v := by linear_combination v*he
  have forwardC (z : K) : forward (C z) = C z :=
    eval₂Hom_C _ _ _
  have inverseC (z : K) : inverse (C z) = C z :=
    eval₂Hom_C _ _ _
  have inverseE (i : Fin 6) : inverse (X (.inl i)) =
      ordinaryPairInverse ω (fun j => X (.inl j)) i :=
    eval₂Hom_X' _ _ _
  have inverseY (i : Fin 6) : inverse (X (.inr (.inl i))) =
      ordinaryPairInverse ω (fun j => X (.inr (.inl j))) i :=
    eval₂Hom_X' _ _ _
  have inverseZ (i : Fin 3) : inverse (X (.inr (.inr i))) = X (.inr (.inr i)) :=
    eval₂Hom_X' _ _ _
  have forwardPairInverse (x : Fin 6 → B) (i : Fin 6) :
      forward (ordinaryPairInverse ω x i) = ordinaryPairInverse ω (forward ∘ x) i := by
    unfold ordinaryPairInverse
    split <;> simp only [map_sub, map_mul, forwardC, Function.comp_apply]
  have inversePair (x : Fin 6 → B) (i : Fin 6) :
      inverse (ordinaryPair ω x i) = ordinaryPair ω (inverse ∘ x) i := by
    simp only [ordinaryPair, map_add, map_mul, inverseC, Function.comp_apply]
  have undoForward (x : Fin 6 → B) (i : Fin 6) :
      ordinaryPairInverse ω (ordinaryPair ω x) i = x i := by
    fin_cases i
    · exact l₁ (x 0) (x 1)
    · exact l₂ (x 0) (x 1)
    · exact l₁ (x 2) (x 3)
    · exact l₂ (x 2) (x 3)
    · exact l₁ (x 4) (x 5)
    · exact l₂ (x 4) (x 5)
  have undoInverse (x : Fin 6 → B) (i : Fin 6) :
      ordinaryPair ω (ordinaryPairInverse ω x) i = x i := by
    fin_cases i
    · exact r₁ (x 0) (x 1)
    · exact r₂ (x 0) (x 1)
    · exact r₁ (x 2) (x 3)
    · exact r₂ (x 2) (x 3)
    · exact r₁ (x 4) (x 5)
    · exact r₂ (x 4) (x 5)
  have forwardE (i : Fin 6) : forward (X (.inl i)) =
      ordinaryPair ω (fun j => X (.inl j)) i :=
    eval₂Hom_X' _ _ _
  have forwardY (i : Fin 6) : forward (X (.inr (.inl i))) =
      ordinaryPair ω (fun j => X (.inr (.inl j))) i :=
    eval₂Hom_X' _ _ _
  have forwardZ (i : Fin 3) : forward (X (.inr (.inr i))) = X (.inr (.inr i)) :=
    minimumOrdinarySubstitution_z ω i
  have rightInv : forward.comp inverse = RingHom.id B := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingHom.id_apply, inverseC, forwardC]
    · intro v
      change forward (inverse (X v)) = X v
      rcases v with i | (i | i)
      · simp only [inverseE, forwardPairInverse, Function.comp_def, forwardE]
        exact undoForward (fun j => X (.inl j)) i
      · simp only [inverseY, forwardPairInverse, Function.comp_def, forwardY]
        exact undoForward (fun j => X (.inr (.inl j))) i
      · rw [inverseZ, forwardZ]
  have leftInv : inverse.comp forward = RingHom.id B := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingHom.id_apply, forwardC, inverseC]
    · intro v
      change inverse (forward (X v)) = X v
      rcases v with i | (i | i)
      · simp only [forwardE, inversePair, Function.comp_def, inverseE]
        exact undoInverse (fun j => X (.inl j)) i
      · simp only [forwardY, inversePair, Function.comp_def, inverseY]
        exact undoInverse (fun j => X (.inr (.inl j))) i
      · rw [forwardZ, inverseZ]
  exact RingEquiv.ofRingHom forward inverse rightInv leftInv

theorem minimumOrdinarySubstitution_map_ring {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (ω : R) :
    (map f).comp (minimumOrdinarySubstitution ω) =
      (minimumOrdinarySubstitution (f ω)).comp (map f) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [minimumOrdinarySubstitution]
  · rintro (i | (i | k))
    · fin_cases i <;> simp [minimumOrdinarySubstitution, ordinaryPair, ordinaryPairRoot,
        ordinaryRealSlot, ordinaryImaginarySlot, map_pow]
    · fin_cases i <;> simp [minimumOrdinarySubstitution, ordinaryPair, ordinaryPairRoot,
        ordinaryRealSlot, ordinaryImaginarySlot, map_pow]
    · simp [minimumOrdinarySubstitution]

theorem minimumOrdinarySubstitution_map {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K) :
    (map f).comp ordinarySub =
      (minimumOrdinarySubstitution (f QuadraticAlgebra.omega)).comp (map f) :=
  minimumOrdinarySubstitution_map_ring f QuadraticAlgebra.omega

 theorem int_map_ordinary_coefficients {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)
    (P : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) (Q : MvPolynomial TestVariable ℤ)
    (hQ : map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) Q = ordinarySub P) :
    map (Int.castRingHom K) Q =
      minimumOrdinarySubstitution (f QuadraticAlgebra.omega) (map f P) := by
  have hcast : f.comp (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) = Int.castRingHom K := by
    ext i
    exact map_intCast f i
  rw [← hcast, ← MvPolynomial.map_map, hQ]
  exact DFunLike.congr_fun (minimumOrdinarySubstitution_map f) P

theorem minimum_test_ordinary_L_over {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K) :
    map (Int.castRingHom K) minimumTestLOrdinary =
      minimumOrdinarySubstitution (f QuadraticAlgebra.omega) (minimumTestL K) := by
  rw [int_map_ordinary_coefficients f _ _ minimum_test_ordinary_L_coefficients]
  simp only [minimumTestL, map_prod, map_X]

theorem minimum_test_ordinary_V_over {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K) (k : Fin 3) :
    map (Int.castRingHom K) (minimumTestVOrdinary k) =
      minimumOrdinarySubstitution (f QuadraticAlgebra.omega)
        (minimumShiftedNumerator (f QuadraticAlgebra.omega) k) := by
  rw [int_map_ordinary_coefficients f _ _ (minimum_test_ordinary_V_coefficients k)]
  congr 1
  simp only [minimumTestVCoord, minimumShiftedNumerator, minimumTestL, map_add, map_mul,
    map_sum, map_prod, map_X, map_C, baseCoordinateIntegral_eq f]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i _
  ring





end OrdinaryCoordinates

end FourCubes.Minimum


