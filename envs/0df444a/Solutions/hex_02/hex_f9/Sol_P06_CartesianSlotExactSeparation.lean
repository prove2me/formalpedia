-- Prove2me | solution 1 for P06_CartesianSlotExactSeparation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T11:18:01.709888+00:00
-- url     : https://prove2.me/submissions/f7406422-f4f4-4544-ab77-71c91f43f7f2

import Definitions.hex_ba.hex_cb.Def_P06_CartesianSlotSeparation
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finsupp.Weight


open MvPolynomial
noncomputable section

abbrev R := MvPolynomial (Fin 4) (ZMod 2)

theorem add_self_poly (p : R) : p + p = 0 := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_add, coeff_zero]
  exact ZModModule.add_self _



noncomputable section

theorem expandTerm3 {S : Type} [CommSemiring S] (a b p q : S) :
    (1 + b) * a * (1 + p * q) =
      a + a * b + a * (p * q) + (a * b) * (p * q) := by
  calc
    (1 + b) * a * (1 + p * q) =
        ((1 + b) * a) + ((1 + b) * a) * (p * q) := by
          rw [mul_add, mul_one]
    _ = (a + b * a) + (a * (p * q) + (b * a) * (p * q)) := by
          simp only [add_mul, one_mul]
    _ = a + a * b + a * (p * q) + (a * b) * (p * q) := by
          ac_rfl

#print axioms expandTerm3



noncomputable section

theorem expandTerm4 {S : Type} [CommSemiring S] (a b p q : S) :
    (1 + q) * p * (1 + a * b) =
      p + p * q + (a * b) * p + (a * b) * (p * q) := by
  calc
    (1 + q) * p * (1 + a * b) =
        ((1 + q) * p) + ((1 + q) * p) * (a * b) := by
          rw [mul_add, mul_one]
    _ = (p + q * p) + (p * (a * b) + (q * p) * (a * b)) := by
          simp only [add_mul, one_mul]
    _ = p + p * q + (a * b) * p + (a * b) * (p * q) := by
          ac_rfl

#print axioms expandTerm4



noncomputable section

theorem expandTerm5Left {S : Type} [CommSemiring S] (a b p : S) :
    (1 + a + a * b) * (1 + p) =
      1 + p + a + a * p + a * b + (a * b) * p := by
  simp only [mul_add, add_mul, one_mul]
  ac_rfl

theorem expandTerm5Right {S : Type} [CommSemiring S] (a b p q : S) :
    (1 + a + a * b) * (p * q) =
      p * q + a * (p * q) + (a * b) * (p * q) := by
  simp only [add_mul]
  ac_rfl

theorem expandTerm5 {S : Type} [CommSemiring S] (a b p q : S) :
    (1 + a + a * b) * (1 + p + p * q) =
      1 + p + p * q + a + a * p + a * (p * q) +
        a * b + (a * b) * p + (a * b) * (p * q) := by
  rw [show 1 + p + p * q = (1 + p) + p * q by rfl, mul_add,
    expandTerm5Left, expandTerm5Right]
  ac_rfl

#print axioms expandTerm5



noncomputable section

theorem degreeTwoIdentity {S : Type} [CommSemiring S]
    (h2 : ∀ z : S, z + z = 0) (a b p q : S) :
    a * p + a * b * p * q +
      (1 + b) * a * (1 + p * q) +
      (1 + q) * p * (1 + a * b) +
      (1 + a + a * b) * (1 + p + p * q) = 1 := by
  calc
    a * p + a * b * p * q +
      (1 + b) * a * (1 + p * q) +
      (1 + q) * p * (1 + a * b) +
      (1 + a + a * b) * (1 + p + p * q)
        =
      1 + (a * p + a * p) +
      ((a * b) * (p * q) + (a * b) * (p * q) +
       ((a * b) * (p * q) + (a * b) * (p * q))) +
      (a + a) + (a * b + a * b) +
      (a * (p * q) + a * (p * q)) +
      (p + p) + (p * q + p * q) +
      ((a * b) * p + (a * b) * p) := by
        rw [expandTerm3, expandTerm4, expandTerm5]
        ac_rfl
    _ = 1 := by simp only [h2, add_zero, zero_add]

#print axioms degreeTwoIdentity



noncomputable section

def nativeDegreeTwo {S : Type} [CommSemiring S]
    (a b p q : S) : S :=
  a * p + (a * p) * (b * q) +
    (1 + b) * a * (p + q + (1 + p + q + p * q)) +
    (1 + q) * p * (a + b + (1 + a + b + a * b)) +
    b * q + b * (1 + p + q + p * q) +
    (1 + a + b + a * b) * q +
    (1 + a + b + a * b) * (1 + p + q + p * q)

theorem nativeDegreeTwo_eq_genericD {S : Type} [CommSemiring S]
    (h2 : ∀ z : S, z + z = 0) (a b p q : S) :
    nativeDegreeTwo a b p q =
      (a * p + a * b * p * q +
        (1 + b) * a * (1 + p * q) +
        (1 + q) * p * (1 + a * b) +
        (1 + a + a * b) * (1 + p + p * q)) := by
  have hC : a + b + (1 + a + b + a * b) = 1 + a * b := by
    calc
      a + b + (1 + a + b + a * b) = 1 + (a + a) + (b + b) + a * b := by ac_rfl
      _ = 1 + a * b := by simp only [h2, add_zero, zero_add]
  have hBC : b + (1 + a + b + a * b) = 1 + a + a * b := by
    calc
      b + (1 + a + b + a * b) = 1 + a + (b + b) + a * b := by ac_rfl
      _ = 1 + a + a * b := by simp only [h2, add_zero]
  have hR : q + (1 + p + q + p * q) = 1 + p + p * q := by
    calc
      q + (1 + p + q + p * q) = 1 + p + (q + q) + p * q := by ac_rfl
      _ = 1 + p + p * q := by simp only [h2, add_zero, zero_add]
  have hPQ : p + q + (1 + p + q + p * q) = 1 + p * q := by
    calc
      p + q + (1 + p + q + p * q) = 1 + (p + p) + (q + q) + p * q := by ac_rfl
      _ = 1 + p * q := by simp only [h2, add_zero, zero_add]
  have hTail :
      b * q + b * (1 + p + q + p * q) +
        (1 + a + b + a * b) * q +
        (1 + a + b + a * b) * (1 + p + q + p * q) =
      (1 + a + a * b) * (1 + p + p * q) := by
    calc
      b * q + b * (1 + p + q + p * q) +
        (1 + a + b + a * b) * q +
        (1 + a + b + a * b) * (1 + p + q + p * q) =
        (b + (1 + a + b + a * b)) *
          (q + (1 + p + q + p * q)) := by
            simp only [mul_add, add_mul, one_mul]
            ac_rfl
      _ = (1 + a + a * b) * (1 + p + p * q) := by rw [hBC, hR]
  have hProd : (a * p) * (b * q) = a * b * p * q := by ac_rfl
  calc
    nativeDegreeTwo a b p q =
      (a * p + (a * p) * (b * q) +
        (1 + b) * a * (p + q + (1 + p + q + p * q)) +
        (1 + q) * p * (a + b + (1 + a + b + a * b))) +
        (b * q + b * (1 + p + q + p * q) +
          (1 + a + b + a * b) * q +
          (1 + a + b + a * b) * (1 + p + q + p * q)) := by
            unfold nativeDegreeTwo
            ac_rfl
    _ = a * p + a * b * p * q +
        (1 + b) * a * (1 + p * q) +
        (1 + q) * p * (1 + a * b) +
        (1 + a + a * b) * (1 + p + p * q) := by
          rw [hTail, hPQ, hC, hProd]

#print axioms nativeDegreeTwo_eq_genericD



noncomputable section

theorem nativeDegreeTwo_eq_one {S : Type} [CommSemiring S]
    (h2 : ∀ z : S, z + z = 0) (a b p q : S) :
    nativeDegreeTwo a b p q = 1 := by
  calc
    nativeDegreeTwo a b p q =
      a * p + a * b * p * q +
        (1 + b) * a * (1 + p * q) +
        (1 + q) * p * (1 + a * b) +
        (1 + a + a * b) * (1 + p + p * q) :=
          nativeDegreeTwo_eq_genericD h2 a b p q
    _ = 1 := degreeTwoIdentity h2 a b p q

#print axioms nativeDegreeTwo_eq_one



noncomputable section

def originalSourceSpecialization {S : Type} [CommSemiring S]
    (a b c p q r y v : S) : S :=
  a * p + (a * p) * (b * q) +
    y * (a * p + a * q + a * r) +
    v * (a * p + b * p + c * p) +
    (b * q + b * r + c * q + c * r)

theorem originalSourceSpecializesToD {S : Type} [CommSemiring S]
    (h2 : ∀ z : S, z + z = 0) (a b c p q r y v : S)
    (hy : y = 1 + b) (hv : v = 1 + q)
    (hc : c = 1 + a + b + a * b)
    (hr : r = 1 + p + q + p * q) :
    originalSourceSpecialization a b c p q r y v =
      nativeDegreeTwo a b p q := by
  have habc : a + b + c = 1 + a * b := by
    rw [hc]
    calc
      a + b + (1 + a + b + a * b) = 1 + (a + a) + (b + b) + a * b := by ac_rfl
      _ = 1 + a * b := by simp only [h2, add_zero]
  have hbc : b + c = 1 + a + a * b := by
    rw [hc]
    calc
      b + (1 + a + b + a * b) = 1 + a + (b + b) + a * b := by ac_rfl
      _ = 1 + a + a * b := by simp only [h2, add_zero]
  have hpqr : p + q + r = 1 + p * q := by
    rw [hr]
    calc
      p + q + (1 + p + q + p * q) = 1 + (p + p) + (q + q) + p * q := by ac_rfl
      _ = 1 + p * q := by simp only [h2, add_zero]
  have hqr : q + r = 1 + p + p * q := by
    rw [hr]
    calc
      q + (1 + p + q + p * q) = 1 + p + (q + q) + p * q := by ac_rfl
      _ = 1 + p + p * q := by simp only [h2, add_zero]
  have hA : a * p + a * q + a * r = a * (p + q + r) := by
    simp only [mul_add]
  have hP : a * p + b * p + c * p = (a + b + c) * p := by
    simp only [add_mul]
  have hTail : b * q + b * r + c * q + c * r =
      (b + c) * (q + r) := by
    simp only [mul_add, add_mul]
    ac_rfl
  calc
    originalSourceSpecialization a b c p q r y v =
      a * p + (a * p) * (b * q) +
        (1 + b) * a * (p + q + r) +
        (1 + q) * p * (a + b + c) +
        (b + c) * (q + r) := by
          unfold originalSourceSpecialization
          rw [hy, hv, hA, hP, hTail]
          ac_rfl
    _ = nativeDegreeTwo a b p q := by
      rw [hpqr, habc, hbc, hqr]
      have hprod : (a * p) * (b * q) = a * b * p * q := by ac_rfl
      rw [hprod]
      exact (nativeDegreeTwo_eq_genericD h2 a b p q).symm

#print axioms originalSourceSpecializesToD



noncomputable section

theorem cancellationRelations {S : Type} [CommSemiring S]
    (h2 : ∀ z : S, z + z = 0) (x y : S) :
    x = 1 + (1 + x) ∧
    x * y = 1 + (1 + x) + (1 + y) + (1 + x) * (1 + y) := by
  constructor
  · have h1 := h2 (1 : S)
    calc
      x = x + 0 := by simp
      _ = x + (1 + 1) := by rw [h1]
      _ = 1 + (1 + x) := by ac_rfl
  · exact (calc
      1 + (1 + x) + (1 + y) + (1 + x) * (1 + y) =
          (1 + 1 + 1 + 1) + (x + x) + (y + y) + x * y := by
            simp only [mul_add, add_mul, one_mul]
            ac_rfl
      _ = x * y := by simp only [h2, add_zero, zero_add]).symm



open MvPolynomial
noncomputable section

def sx : R := X 0
def sy : R := X 1
def su : R := X 2
def sv : R := X 3
def sA : R := 1 + sx
def sB : R := 1 + sy
def sP : R := 1 + su
def sQ : R := 1 + sv

def explicitDegreeTwoSpecialization : R :=
  originalSourceSpecialization sA sB (sx * sy) sP sQ (su * sv) sy sv

theorem explicitDegreeTwoSpecialization_eq_one :
    explicitDegreeTwoSpecialization = 1 := by
  have hY := (cancellationRelations add_self_poly sy sy).1
  have hV := (cancellationRelations add_self_poly sv sv).1
  have hC := (cancellationRelations add_self_poly sx sy).2
  have hR := (cancellationRelations add_self_poly su sv).2
  have hY' : sy = 1 + sB := by simpa [sB] using hY
  have hV' : sv = 1 + sQ := by simpa [sQ] using hV
  have hC' : sx * sy = 1 + sA + sB + sA * sB := by
    simpa [sA, sB] using hC
  have hR' : su * sv = 1 + sP + sQ + sP * sQ := by
    simpa [sP, sQ] using hR
  calc
    explicitDegreeTwoSpecialization = nativeDegreeTwo sA sB sP sQ := by
      unfold explicitDegreeTwoSpecialization
      exact originalSourceSpecializesToD add_self_poly sA sB (sx * sy)
        sP sQ (su * sv) sy sv hY' hV' hC' hR'
    _ = 1 := nativeDegreeTwo_eq_one add_self_poly sA sB sP sQ

#print axioms explicitDegreeTwoSpecialization_eq_one



open MvPolynomial
noncomputable section

def nativeSourcePolynomial : MvPolynomial (Fin 13) (ZMod 2) :=
  X 4 + X 4 * X 8 + X 1 * (X 4 + X 5 + X 6) +
    X 3 * (X 4 + X 7 + X 10) + (X 8 + X 9 + X 11 + X 12)

def nativeSlotSubstitution (i : Fin 13) : R :=
  match i.val with
  | 0 => sx
  | 1 => sy
  | 2 => su
  | 3 => sv
  | 4 => sA * sP
  | 5 => sA * sQ
  | 6 => sA * (su * sv)
  | 7 => sB * sP
  | 8 => sB * sQ
  | 9 => sB * (su * sv)
  | 10 => (sx * sy) * sP
  | 11 => (sx * sy) * sQ
  | 12 => (sx * sy) * (su * sv)
  | _ => 0

theorem nativeSource_specializes :
    MvPolynomial.aeval nativeSlotSubstitution nativeSourcePolynomial =
      originalSourceSpecialization sA sB (sx * sy) sP sQ (su * sv) sy sv := by
  simp [nativeSourcePolynomial, nativeSlotSubstitution, originalSourceSpecialization]

#print axioms nativeSource_specializes



open MvPolynomial
noncomputable section

def x : R := X 0
def y : R := X 1
def A : R := 1 + x
def B : R := 1 + y

theorem factorAB : A + x * B + x * y = 1 := by
  have h₁ := add_self_poly x
  have h₂ := add_self_poly (x * y)
  unfold A B
  calc
    (1 + x) + x * (1 + y) + x * y =
        1 + (x + x) + (x * y + x * y) := by
          rw [mul_add, mul_one]
          ac_rfl
    _ = 1 := by rw [h₁, h₂]; simp

#print axioms factorAB



open MvPolynomial
noncomputable section

def u : R := X 2
def v : R := X 3
def P : R := 1 + u
def Q : R := 1 + v

theorem factorPQ : P + u * Q + u * v = 1 := by
  have h₁ := add_self_poly u
  have h₂ := add_self_poly (u * v)
  unfold P Q
  calc
    (1 + u) + u * (1 + v) + u * v =
        1 + (u + u) + (u * v + u * v) := by
          rw [mul_add, mul_one]
          ac_rfl
    _ = 1 := by rw [h₁, h₂]; simp

#print axioms factorPQ



noncomputable section

theorem cartesianProductExpansion {S : Type} [CommSemiring S]
    (a b c p q r x u : S) :
    (a + x * b + c) * (p + u * q + r) =
      a * p + u * (a * q) + a * r +
        x * (b * p) + (x * u) * (b * q) + x * (b * r) +
        c * p + u * (c * q) + c * r := by
  simp only [mul_add, add_mul]
  ac_rfl

#print axioms cartesianProductExpansion



theorem nativeCertificate_specializes_to_one :
    MvPolynomial.aeval nativeSlotSubstitution nativeSourcePolynomial = 1 := by
  calc
    MvPolynomial.aeval nativeSlotSubstitution nativeSourcePolynomial =
        explicitDegreeTwoSpecialization := nativeSource_specializes
    _ = 1 := explicitDegreeTwoSpecialization_eq_one

#print axioms nativeCertificate_specializes_to_one



open MvPolynomial
noncomputable section

def degreeThreeSourcePolynomial : MvPolynomial (Fin 13) (ZMod 2) :=
  X 4 + X 2 * X 5 + X 6 + X 0 * X 7 +
    (X 0 * X 2) * X 8 + X 0 * X 9 + X 10 + X 2 * X 11 + X 12

theorem degreeThreeSource_specializes :
    MvPolynomial.aeval nativeSlotSubstitution degreeThreeSourcePolynomial =
      (sA + sx * sB + sx * sy) * (sP + su * sQ + su * sv) := by
  simp [degreeThreeSourcePolynomial, nativeSlotSubstitution]
  exact (cartesianProductExpansion sA sB (sx * sy) sP sQ (su * sv) sx su).symm

theorem degreeThreeCertificate_specializes_to_one :
    MvPolynomial.aeval nativeSlotSubstitution degreeThreeSourcePolynomial = 1 := by
  rw [degreeThreeSource_specializes]
  change (A + x * B + x * y) * (P + u * Q + u * v) = 1
  rw [factorAB, factorPQ]
  simp

#print axioms degreeThreeCertificate_specializes_to_one



open MvPolynomial
noncomputable section

private theorem tdAddLe {σ : Type} {R : Type} [CommSemiring R]
    (p q : MvPolynomial σ R) {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) :
    (p + q).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

private theorem tdXLeOne (i : Fin 13) :
    (X i : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 1 := by
  simp

private theorem tdProductXXLeTwo (i j : Fin 13) :
    ((X i : MvPolynomial (Fin 13) (ZMod 2)) * X j).totalDegree ≤ 2 := by
  calc
    _ ≤ (X i : MvPolynomial (Fin 13) (ZMod 2)).totalDegree +
      (X j : MvPolynomial (Fin 13) (ZMod 2)).totalDegree := totalDegree_mul _ _
    _ ≤ 2 := by simp

private theorem tdProductXXXLeThree (i j k : Fin 13) :
    (((X i : MvPolynomial (Fin 13) (ZMod 2)) * X j) * X k).totalDegree ≤ 3 := by
  calc
    _ ≤ ((X i : MvPolynomial (Fin 13) (ZMod 2)) * X j).totalDegree +
      (X k : MvPolynomial (Fin 13) (ZMod 2)).totalDegree := totalDegree_mul _ _
    _ ≤ 3 := by
      exact (Nat.add_le_add (tdProductXXLeTwo i j) (tdXLeOne k)).trans
        (by decide : 2 + 1 ≤ 3)

private theorem tdLinearTripleLeOne (i j k : Fin 13) :
    (X i + X j + X k : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 1 := by
  apply tdAddLe
  · apply tdAddLe <;> simp
  · simp

private theorem tdVariableTimesTripleLeTwo (i j k l : Fin 13) :
    ((X i : MvPolynomial (Fin 13) (ZMod 2)) * (X j + X k + X l)).totalDegree ≤ 2 := by
  calc
    _ ≤ (X i : MvPolynomial (Fin 13) (ZMod 2)).totalDegree +
      (X j + X k + X l).totalDegree := totalDegree_mul _ _
    _ ≤ 2 := by
      exact (Nat.add_le_add (tdXLeOne i) (tdLinearTripleLeOne j k l)).trans
        (by decide : 1 + 1 ≤ 2)

theorem nativeSource_totalDegree_le_two : nativeSourcePolynomial.totalDegree ≤ 2 := by
  unfold nativeSourcePolynomial
  have h1 : (X 4 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 := by simp
  have h2 : (X 4 * X 8 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 :=
    tdProductXXLeTwo 4 8
  have hy : (X 1 * (X 4 + X 5 + X 6) : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 :=
    tdVariableTimesTripleLeTwo 1 4 5 6
  have hv : (X 3 * (X 4 + X 7 + X 10) : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 :=
    tdVariableTimesTripleLeTwo 3 4 7 10
  have ht : (X 8 + X 9 + X 11 + X 12 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 := by
    apply tdAddLe
    · apply tdAddLe
      · apply tdAddLe <;> simp
      · simp
    · simp
  have h12 := tdAddLe (X 4 : MvPolynomial (Fin 13) (ZMod 2)) (X 4 * X 8) h1 h2
  have h123 := tdAddLe (X 4 + X 4 * X 8 : MvPolynomial (Fin 13) (ZMod 2))
    (X 1 * (X 4 + X 5 + X 6)) h12 hy
  have h1234 := tdAddLe
    (X 4 + X 4 * X 8 + X 1 * (X 4 + X 5 + X 6) :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 3 * (X 4 + X 7 + X 10)) h123 hv
  exact tdAddLe
    (X 4 + X 4 * X 8 + X 1 * (X 4 + X 5 + X 6) +
      X 3 * (X 4 + X 7 + X 10))
    (X 8 + X 9 + X 11 + X 12) h1234 ht

theorem degreeThreeSource_totalDegree_le_three :
    degreeThreeSourcePolynomial.totalDegree ≤ 3 := by
  unfold degreeThreeSourcePolynomial
  have h4 : (X 4 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h25 : (X 2 * X 5 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 2 5) (by decide : 2 ≤ 3)
  have h6 : (X 6 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h07 : (X 0 * X 7 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 0 7) (by decide : 2 ≤ 3)
  have h028 : ((X 0 * X 2) * X 8 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 :=
    tdProductXXXLeThree 0 2 8
  have h09 : (X 0 * X 9 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 0 9) (by decide : 2 ≤ 3)
  have h10 : (X 10 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h211 : (X 2 * X 11 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 2 11) (by decide : 2 ≤ 3)
  have h12 : (X 12 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h1 := tdAddLe (X 4 : MvPolynomial (Fin 13) (ZMod 2)) (X 2 * X 5) h4 h25
  have h2 := tdAddLe (X 4 + X 2 * X 5 : MvPolynomial (Fin 13) (ZMod 2)) (X 6) h1 h6
  have h3 := tdAddLe (X 4 + X 2 * X 5 + X 6 : MvPolynomial (Fin 13) (ZMod 2))
    (X 0 * X 7) h2 h07
  have h4' := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 : MvPolynomial (Fin 13) (ZMod 2))
    ((X 0 * X 2) * X 8) h3 h028
  have h5 := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 0 * X 9) h4' h09
  have h6' := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 + X 0 * X 9 :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 10) h5 h10
  have h7 := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 + X 0 * X 9 + X 10 :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 2 * X 11) h6' h211
  exact tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 +
      X 0 * X 9 + X 10 + X 2 * X 11)
    (X 12) h7 h12

#print axioms nativeSource_totalDegree_le_two
#print axioms degreeThreeSource_totalDegree_le_three



structure E where
  x : Fin 4
  y : Fin 4
  z : Fin 4
  w : Fin 4
  deriving DecidableEq

abbrev MonomialSupport := Finset E

def e4 (a b c d : Fin 4) : E := ⟨a, b, c, d⟩
def zeroE : E := e4 0 0 0 0

def plusCoord (a b : Fin 4) : Option (Fin 4) :=
  let n := a.val + b.val
  if h : n < 4 then some ⟨n, h⟩ else none

def plusE (a b : E) : Option E := do
  let x ← plusCoord a.x b.x
  let y ← plusCoord a.y b.y
  let z ← plusCoord a.z b.z
  let w ← plusCoord a.w b.w
  pure (e4 x y z w)

def polyAdd (a b : MonomialSupport) : MonomialSupport := (a \ b) ∪ (b \ a)

def polyMul (a b : MonomialSupport) : MonomialSupport :=
  let pairs := a.product b
  let candidates := pairs.image fun pair => (plusE pair.1 pair.2).getD zeroE
  candidates.filter fun e =>
    decide ((pairs.filter fun pair => plusE pair.1 pair.2 = some e).card % 2 = 1)

def oneP : MonomialSupport := {zeroE}
def varP (i : Fin 4) : MonomialSupport :=
  match i.val with
  | 0 => {e4 1 0 0 0}
  | 1 => {e4 0 1 0 0}
  | 2 => {e4 0 0 1 0}
  | _ => {e4 0 0 0 1}

def xP : MonomialSupport := varP 0
def yP : MonomialSupport := varP 1
def uP : MonomialSupport := varP 2
def vP : MonomialSupport := varP 3

def sourceColumnP (i : Fin 13) : MonomialSupport :=
  let a := polyAdd oneP xP
  let b := polyAdd oneP yP
  let p := polyAdd oneP uP
  let q := polyAdd oneP vP
  match i.val with
  | 0 => polyMul a p
  | 1 => polyMul a q
  | 2 => polyMul a (polyMul uP vP)
  | 3 => polyMul b p
  | 4 => polyMul b q
  | 5 => polyMul b (polyMul uP vP)
  | 6 => polyMul (polyMul xP yP) p
  | 7 => polyMul (polyMul xP yP) q
  | 8 => polyMul (polyMul xP yP) (polyMul uP vP)
  | 9 => polyAdd (polyMul xP xP) xP
  | 10 => polyAdd (polyMul yP yP) yP
  | 11 => polyAdd (polyMul uP uP) uP
  | 12 => polyAdd (polyMul vP vP) vP
  | _ => ∅

def candidateP (r : Option (Fin 4)) (i : Fin 13) : MonomialSupport :=
  match r with
  | none => sourceColumnP i
  | some t => polyMul (varP t) (sourceColumnP i)

def dualSupportP : MonomialSupport := {
  e4 0 0 0 0, e4 1 0 0 0, e4 2 0 0 0, e4 3 0 0 0,
  e4 0 1 0 0, e4 0 2 0 0, e4 0 3 0 0,
  e4 0 0 1 0, e4 1 0 1 0, e4 2 0 1 0,
  e4 0 1 1 0, e4 0 2 1 0,
  e4 0 0 2 0, e4 1 0 2 0, e4 0 1 2 0,
  e4 0 0 3 0,
  e4 0 0 0 1, e4 1 0 0 1, e4 2 0 0 1,
  e4 0 1 0 1, e4 0 2 0 1,
  e4 0 0 0 2, e4 1 0 0 2, e4 0 1 0 2,
  e4 0 0 0 3
}

def dualP (p : MonomialSupport) : Bool :=
  Finset.sum dualSupportP fun e => decide (e ∈ p)
abbrev ColumnIndex := Option (Fin 4) × Fin 13

theorem dualFirstColumn : dualP (candidateP none 0) = false := by decide
theorem bitvector_dual_annihilates_all_65 :
    ∀ r : Option (Fin 4), ∀ i : Fin 13, dualP (candidateP r i) = false := by
  decide

theorem bitvector_dual_detects_constant : dualP oneP = true := by
  decide

#print axioms bitvector_dual_annihilates_all_65
#print axioms bitvector_dual_detects_constant
theorem dual_support_has_25_monomials : dualSupportP.card = 25 := by decide

theorem column_index_has_65_coordinates : Fintype.card ColumnIndex = 65 := by decide

#print axioms dual_support_has_25_monomials
#print axioms column_index_has_65_coordinates
def columnBitCombination (c : ColumnIndex → Bool) (e : E) : Bool :=
  Finset.univ.sum fun i : ColumnIndex =>
    c i * decide (e ∈ candidateP i.1 i.2)

def dualBits (f : E → Bool) : Bool :=
  Finset.sum dualSupportP f

theorem dualBits_linear (c : ColumnIndex → Bool) :
    dualBits (columnBitCombination c) =
      Finset.univ.sum (fun i : ColumnIndex =>
        c i * dualP (candidateP i.1 i.2)) := by
  unfold dualBits columnBitCombination dualP
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

theorem no_column_combination_is_one (c : ColumnIndex → Bool)
    (h : columnBitCombination c = fun e => decide (e = zeroE)) : False := by
  have hdual := congrArg dualBits h
  rw [dualBits_linear] at hdual
  have hzero : Finset.univ.sum (fun i : ColumnIndex =>
      c i * dualP (candidateP i.1 i.2)) = false := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [bitvector_dual_annihilates_all_65 i.1 i.2]
    cases c i <;> rfl
  rw [hzero] at hdual
  have hone : dualBits (fun e => decide (e = zeroE)) = true := by decide
  rw [hone] at hdual
  cases hdual

#print axioms dualBits_linear
#print axioms no_column_combination_is_one



open MvPolynomial



theorem slotExp_parts (d : SlotExp) :
    d = (xPart d).mapDomain Sum.inl + (slotPart d).mapDomain Sum.inr := by
  classical
  ext a
  cases a with
  | inl i =>
      simp [xPart, slotPart,
        Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range, Finsupp.comapDomain,
        Fintype.sum_sum_type]
  | inr i =>
      simp [xPart, slotPart,
        Finsupp.mapDomain_apply Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range, Finsupp.comapDomain,
        Fintype.sum_sum_type]

theorem slotExp_degree_parts (d : SlotExp) :
    d.degree = (xPart d).degree + (slotPart d).degree := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  simp [xPart, slotPart, Finsupp.comapDomain, Fintype.sum_sum_type]
theorem degree_le_one_shape {σ : Type*} (d : σ →₀ ℕ) (h : d.degree ≤ 1) :
    d = 0 ∨ ∃ i, d = Finsupp.single i 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | hone
  · exact Or.inl ((Finsupp.degree_eq_zero_iff d).mp h0)
  · right
    obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff _).mp hone
    exact ⟨i, rfl⟩

theorem supported_exponent_is_one_slot_affine
    (C : MvPolynomial SlotVar Bool) (d : SlotExp)
    (hd : d ∈ C.support)
    (hSlot : (slotPart d).degree ≤ 1)
    (hNoPure : (slotPart d).degree ≠ 0)
    (hTotal : C.totalDegree ≤ 2) :
    ∃ i : Fin 13,
      d = Finsupp.single (Sum.inr i) 1 ∨
      ∃ j : Fin 4, d = Finsupp.single (Sum.inl j) 1 +
        Finsupp.single (Sum.inr i) 1 := by
  classical
  have hdeg : d.degree ≤ 2 := by
    have h : d.degree ≤ C.totalDegree := by
      have h' := MvPolynomial.le_totalDegree hd
      rw [Finsupp.sum_fintype _ _ (by intro; rfl)] at h'
      simpa [Finsupp.degree_eq_sum] using h'
    exact h.trans hTotal
  have hslot : (slotPart d).degree = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSlot with h | h
    · exact (hNoPure h).elim
    · exact h
  have hx : (xPart d).degree ≤ 1 := by
    rw [slotExp_degree_parts d] at hdeg
    rw [hslot] at hdeg
    have h' : (xPart d).degree + 1 ≤ 1 + 1 := by simpa using hdeg
    exact Nat.add_le_add_iff_right.mp h'
  rcases degree_le_one_shape (slotPart d) hSlot with hs0 | ⟨i, hi⟩
  · have : (slotPart d).degree = 0 := by simp [hs0]
    exact (hNoPure this).elim
  · rcases degree_le_one_shape (xPart d) hx with hx0 | ⟨j, hj⟩
    · refine ⟨i, Or.inl ?_⟩
      rw [slotExp_parts d, hi, hx0]
      simp
    · refine ⟨i, Or.inr ⟨j, ?_⟩⟩
      rw [slotExp_parts d, hi, hj]
      simp [add_comm]
theorem exp_eq_map_inl_of_slotPart_zero (d : SlotExp) (h : slotPart d = 0) :
    d = (xPart d).mapDomain Sum.inl := by
  calc
    d = (xPart d).mapDomain Sum.inl + (slotPart d).mapDomain Sum.inr :=
      slotExp_parts d
    _ = (xPart d).mapDomain Sum.inl := by simp [h]

theorem exp_eq_of_parts_eq_of_pure (d e : SlotExp)
    (hd : slotPart d = 0) (he : slotPart e = 0)
    (h : xPart d = xPart e) : d = e := by
  rw [slotExp_parts d, slotExp_parts e, hd, he, h]

theorem slotPart_ne_zero_has_slot (d : SlotExp) (h : slotPart d ≠ 0) :
    ∃ i : Fin 13, d (Sum.inr i) ≠ 0 := by
  by_contra hn
  apply h
  ext i
  change d (Sum.inr i) = 0
  exact not_not.mp (not_exists.mp hn i)
theorem dropSlots_monomial_of_pure
    (e : SlotExp) (c : Bool) (hpure : slotPart e = 0) :
    dropSlots (monomial e c) = monomial (xPart e) c := by
  have he := exp_eq_map_inl_of_slotPart_zero e hpure
  have hm : monomial e c = monomial ((xPart e).mapDomain Sum.inl) c :=
    congrArg (fun q => monomial q c) he
  change MvPolynomial.killCompl Sum.inl_injective (monomial e c) =
    monomial (xPart e) c
  rw [hm]
  exact MvPolynomial.killCompl_monomial_mapDomain
    (R := Bool) (σ := Fin 4) (τ := SlotVar) (f := Sum.inl)
    (hf := Sum.inl_injective) (s := xPart e) (c := c)

theorem dropSlots_monomial_of_not_pure
    (e : SlotExp) (c : Bool) (h : slotPart e ≠ 0) :
    dropSlots (monomial e c) = 0 := by
  obtain ⟨i, hi⟩ := slotPart_ne_zero_has_slot e h
  have hiSupport : Sum.inr i ∈ e.support := Finsupp.mem_support_iff.mpr hi
  have hnotRange : Sum.inr i ∉ Set.range (Sum.inl : Fin 4 → SlotVar) := by
    rintro ⟨j, hj⟩
    cases hj
  have hnotSubset : ¬ (↑e.support : Set SlotVar) ⊆
      Set.range (Sum.inl : Fin 4 → SlotVar) := by
    intro hsub
    exact hnotRange (hsub hiSupport)
  have hk := MvPolynomial.killCompl_monomial_eq_zero_of_not_subset
    Sum.inl_injective c hnotSubset
  simpa [dropSlots] using hk

theorem pure_coefficient_survives_dropSlots
    (C : MvPolynomial SlotVar Bool) (d : SlotExp)
    (hd : d ∈ C.support) (hpure : slotPart d = 0) :
    (dropSlots C).coeff (xPart d) = C.coeff d := by
  classical
  have hsum : dropSlots C =
      ∑ e ∈ C.support, dropSlots (monomial e (C.coeff e)) := by
    calc
      dropSlots C = dropSlots (∑ e ∈ C.support, monomial e (C.coeff e)) :=
        congrArg dropSlots C.as_sum
      _ = ∑ e ∈ C.support, dropSlots (monomial e (C.coeff e)) := map_sum _ _ _
  rw [hsum, coeff_sum]
  calc
    (∑ e ∈ C.support, coeff (xPart d) (dropSlots (monomial e (C.coeff e)))) =
        coeff (xPart d) (dropSlots (monomial d (C.coeff d))) := by
      apply Finset.sum_eq_single d
      · intro e he hne
        by_cases hePure : slotPart e = 0
        · have hxe : xPart e ≠ xPart d := by
            intro h
            exact hne (exp_eq_of_parts_eq_of_pure e d hePure hpure h)
          rw [dropSlots_monomial_of_pure e (C.coeff e) hePure]
          simp [coeff_monomial, hxe]
        · rw [dropSlots_monomial_of_not_pure e (C.coeff e) hePure]
          simp
      · intro hnot
        exact (hnot hd).elim
    _ = C.coeff d := by
      rw [dropSlots_monomial_of_pure d (C.coeff d) hpure]
      simp [coeff_monomial]

theorem pure_support_coeff_zero_of_dropSlots_zero
    (C : MvPolynomial SlotVar Bool) (hzero : dropSlots C = 0)
    (d : SlotExp) (hd : d ∈ C.support) (hpure : slotPart d = 0) :
    C.coeff d = 0 := by
  have hcoeff := pure_coefficient_survives_dropSlots C d hd hpure
  rw [hzero] at hcoeff
  simpa using hcoeff.symm
theorem supported_exponent_is_one_slot_affine_of_dropSlots_zero
    (C : MvPolynomial SlotVar Bool) (d : SlotExp)
    (hd : d ∈ C.support)
    (hSlot : (slotPart d).degree ≤ 1)
    (hzero : dropSlots C = 0)
    (hTotal : C.totalDegree ≤ 2) :
    ∃ i : Fin 13,
      d = Finsupp.single (Sum.inr i) 1 ∨
      ∃ j : Fin 4, d = Finsupp.single (Sum.inl j) 1 +
        Finsupp.single (Sum.inr i) 1 := by
  have hNoPure : (slotPart d).degree ≠ 0 := by
    intro hz
    have hpure : slotPart d = 0 := (Finsupp.degree_eq_zero_iff _).mp hz
    have hc := pure_support_coeff_zero_of_dropSlots_zero C hzero d hd hpure
    exact (Finsupp.mem_support_iff.mp hd) hc
  exact supported_exponent_is_one_slot_affine C d hd hSlot hNoPure hTotal
abbrev SlotLinearIndex := Option (Fin 4) × Fin 13

noncomputable def slotExpOf (q : SlotLinearIndex) : SlotExp :=
  Finsupp.single (Sum.inr q.2) 1 +
    match q.1 with
    | none => 0
    | some j => Finsupp.single (Sum.inl j) 1

theorem slotExpOf_shape (i : Fin 13) (j : Option (Fin 4)) :
    slotExpOf (j, i) =
      match j with
      | none => Finsupp.single (Sum.inr i) 1
      | some x => Finsupp.single (Sum.inl x) 1 +
          Finsupp.single (Sum.inr i) 1 := by
  cases j <;> simp [slotExpOf, add_comm]

theorem slotExpOf_injective : Function.Injective slotExpOf := by
  intro ⟨a, i⟩ ⟨b, k⟩ h
  have hi : i = k := by
    by_contra hne
    have hv := congrArg (fun d : SlotExp => d (Sum.inr i)) h
    cases a <;> cases b <;> simp [slotExpOf, Finsupp.single_apply, hne] at hv
  have hab : a = b := by
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some j =>
            have hv := congrArg (fun d : SlotExp => d (Sum.inl j)) h
            simp [slotExpOf, Finsupp.single_apply] at hv
    | some j =>
        cases b with
        | none =>
            have hv := congrArg (fun d : SlotExp => d (Sum.inl j)) h
            simp [slotExpOf, Finsupp.single_apply] at hv
        | some k =>
            have hv := congrArg (fun d : SlotExp => d (Sum.inl j)) h
            have hjk : j = k := by
              by_contra hne
              simp [slotExpOf, Finsupp.single_apply, hne] at hv
            exact congrArg some hjk
  exact Prod.ext hab hi

noncomputable def slotExponentSet : Finset SlotExp :=
  Finset.univ.image slotExpOf

theorem source_polynomial_exact_65_term_decomposition
    (C : MvPolynomial SlotVar Bool)
    (hzero : dropSlots C = 0)
    (hSlot : ∀ d ∈ C.support, (slotPart d).degree ≤ 1)
    (hTotal : C.totalDegree ≤ 2) :
    C = ∑ q ∈ Finset.univ,
      monomial (slotExpOf q) (C.coeff (slotExpOf q)) := by
  classical
  have hsub : C.support ⊆ slotExponentSet := by
    intro d hd
    obtain ⟨i, hshape⟩ :=
      supported_exponent_is_one_slot_affine_of_dropSlots_zero C d hd (hSlot d hd)
        hzero hTotal
    rcases hshape with hconst | ⟨j, hlin⟩
    · refine Finset.mem_image.mpr ⟨(none, i), Finset.mem_univ _, ?_⟩
      rw [slotExpOf_shape]
      exact hconst.symm
    · refine Finset.mem_image.mpr ⟨(some j, i), Finset.mem_univ _, ?_⟩
      rw [slotExpOf_shape]
      exact hlin.symm
  calc
    C = ∑ d ∈ C.support, monomial d (C.coeff d) := C.as_sum
    _ = ∑ d ∈ slotExponentSet, monomial d (C.coeff d) :=
      Finset.sum_subset hsub (by
        intro d hd hnot
        have hc : C.coeff d = 0 := by
          by_contra hne
          exact hnot (Finsupp.mem_support_iff.mpr hne)
        simp [hc])
    _ = ∑ q ∈ Finset.univ, monomial (slotExpOf q) (C.coeff (slotExpOf q)) := by
      change (∑ d ∈ Finset.univ.image slotExpOf,
        monomial d (C.coeff d)) = _
      rw [Finset.sum_image (f := fun d => monomial d (C.coeff d))
        (g := slotExpOf) (Set.injOn_of_injective slotExpOf_injective)]

theorem slot_index_card_65 : Fintype.card SlotLinearIndex = 65 := by
  decide
@[simp] theorem exponent4_eq_iff (a b c d a' b' c' d' : ℕ) :
    exponent4 a b c d = exponent4 a' b' c' d' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    have ha : a = a' := by
      have h0 := congrArg (fun e : Fin 4 →₀ ℕ => e 0) h
      simpa [exponent4] using h0
    have hb : b = b' := by
      have h1 := congrArg (fun e : Fin 4 →₀ ℕ => e 1) h
      simpa [exponent4] using h1
    have hc : c = c' := by
      have h2 := congrArg (fun e : Fin 4 →₀ ℕ => e 2) h
      simpa [exponent4] using h2
    have hd : d = d' := by
      have h3 := congrArg (fun e : Fin 4 →₀ ℕ => e 3) h
      simpa [exponent4] using h3
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp] theorem exponent4_zero : exponent4 0 0 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [exponent4]
@[simp] theorem exponent4_apply_0 (a b c d : ℕ) :
    exponent4 a b c d 0 = a := by simp [exponent4]

@[simp] theorem exponent4_apply_1 (a b c d : ℕ) :
    exponent4 a b c d 1 = b := by simp [exponent4]

@[simp] theorem exponent4_apply_2 (a b c d : ℕ) :
    exponent4 a b c d 2 = c := by simp [exponent4]

@[simp] theorem exponent4_apply_3 (a b c d : ℕ) :
    exponent4 a b c d 3 = d := by simp [exponent4]
@[simp] theorem exponent4_sub_0 (a b c d : ℕ) :
    exponent4 a b c d - Finsupp.single 0 1 = exponent4 (a - 1) b c d := by
  ext i
  fin_cases i <;> simp [exponent4, Finsupp.single_apply]

@[simp] theorem exponent4_sub_1 (a b c d : ℕ) :
    exponent4 a b c d - Finsupp.single 1 1 = exponent4 a (b - 1) c d := by
  ext i
  fin_cases i <;> simp [exponent4, Finsupp.single_apply]

@[simp] theorem exponent4_sub_2 (a b c d : ℕ) :
    exponent4 a b c d - Finsupp.single 2 1 = exponent4 a b (c - 1) d := by
  ext i
  fin_cases i <;> simp [exponent4, Finsupp.single_apply]

@[simp] theorem exponent4_sub_3 (a b c d : ℕ) :
    exponent4 a b c d - Finsupp.single 3 1 = exponent4 a b c (d - 1) := by
  ext i
  fin_cases i <;> simp [exponent4, Finsupp.single_apply]

@[simp] theorem exponent4_support_0 (a b c d : ℕ) :
    (0 : Fin 4) ∈ (exponent4 a b c d).support ↔ a ≠ 0 := by
  simp [Finsupp.mem_support_iff, exponent4]

@[simp] theorem exponent4_support_1 (a b c d : ℕ) :
    (1 : Fin 4) ∈ (exponent4 a b c d).support ↔ b ≠ 0 := by
  simp [Finsupp.mem_support_iff, exponent4]

@[simp] theorem exponent4_support_2 (a b c d : ℕ) :
    (2 : Fin 4) ∈ (exponent4 a b c d).support ↔ c ≠ 0 := by
  simp [Finsupp.mem_support_iff, exponent4]

@[simp] theorem exponent4_support_3 (a b c d : ℕ) :
    (3 : Fin 4) ∈ (exponent4 a b c d).support ↔ d ≠ 0 := by
  simp [Finsupp.mem_support_iff, exponent4]

@[simp] theorem exponent4_eq_zero_iff (a b c d : ℕ) :
    exponent4 a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have hh := h.trans exponent4_zero.symm
    exact (exponent4_eq_iff a b c d 0 0 0 0).mp hh
  · intro h
    have hh := (exponent4_eq_iff a b c d 0 0 0 0).mpr h
    exact hh.trans exponent4_zero

@[simp] theorem zero_eq_exponent4_iff (a b c d : ℕ) :
    0 = exponent4 a b c d ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [← exponent4_zero]
  constructor
  · intro h
    rcases (exponent4_eq_iff 0 0 0 0 a b c d).mp h with ⟨ha, hb, hc, hd⟩
    exact ⟨ha.symm, hb.symm, hc.symm, hd.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

noncomputable def dualExponents : List (Fin 4 →₀ ℕ) :=
  [exponent4 0 0 0 0, exponent4 1 0 0 0, exponent4 2 0 0 0,
   exponent4 3 0 0 0, exponent4 0 1 0 0, exponent4 0 2 0 0,
   exponent4 0 3 0 0, exponent4 0 0 1 0, exponent4 1 0 1 0,
   exponent4 2 0 1 0, exponent4 0 1 1 0, exponent4 0 2 1 0,
   exponent4 0 0 2 0, exponent4 1 0 2 0, exponent4 0 1 2 0,
   exponent4 0 0 3 0, exponent4 0 0 0 1, exponent4 1 0 0 1,
   exponent4 2 0 0 1, exponent4 0 1 0 1, exponent4 0 2 0 1,
   exponent4 0 0 0 2, exponent4 1 0 0 2, exponent4 0 1 0 2,
   exponent4 0 0 0 3]

noncomputable def dualFunctional (p : MvPolynomial (Fin 4) Bool) : Bool :=
  (dualExponents.map p.coeff).sum

theorem dualFunctional_one : dualFunctional 1 = true := by
  simp [dualFunctional, dualExponents, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_one, exponent4_eq_zero_iff, zero_eq_exponent4_iff] <;> decide

theorem dualFunctional_first_column :
    dualFunctional (actualSourceColumn 0) = false := by
  simp [dualFunctional, dualExponents, actualSourceColumn, monomial4,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_add,
    exponent4_eq_iff, exponent4_eq_zero_iff, zero_eq_exponent4_iff] <;> decide
theorem dualFunctional_all_source_columns :
    ∀ i : Fin 13, dualFunctional (actualSourceColumn i) = false := by
  intro i
  fin_cases i <;>
    simp [dualFunctional, dualExponents, actualSourceColumn, monomial4,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_add,
      exponent4_eq_iff, exponent4_eq_zero_iff, zero_eq_exponent4_iff] <;>
    decide

theorem dualFunctional_all_x_times_columns :
    ∀ j : Fin 4, ∀ i : Fin 13,
      dualFunctional (actualSourceColumn i * X j) = false := by
  intro j i
  fin_cases j <;> fin_cases i <;>
    simp [dualFunctional, dualExponents, actualSourceColumn, monomial4,
      MvPolynomial.coeff_mul_X', MvPolynomial.coeff_add,
      exponent4_eq_iff, exponent4_eq_zero_iff, zero_eq_exponent4_iff] <;>
    decide



theorem sourceSpecialization_monomial_none (i : Fin 13) (c : Bool) :
    sourceSpecialization (monomial (slotExpOf (none, i)) c) =
      C c * actualSourceColumn i := by
  simp [sourceSpecialization, slotExpOf, sourceVariableValue,
    MvPolynomial.bind₁_monomial, Finsupp.prod]

theorem sourceSpecialization_monomial_some (j : Fin 4) (i : Fin 13) (c : Bool) :
    sourceSpecialization (monomial (slotExpOf (some j, i)) c) =
      C c * actualSourceColumn i * X j := by
  rw [slotExpOf_shape, MvPolynomial.monomial_single_add]
  rw [map_mul]
  have hx : sourceSpecialization (X (Sum.inl j) ^ 1) = X j := by
    simp [sourceSpecialization, sourceVariableValue]
  rw [hx]
  have hnone := sourceSpecialization_monomial_none i c
  have hm :
      sourceSpecialization (monomial (Finsupp.single (Sum.inr i) 1) c) =
        C c * actualSourceColumn i := by
    simpa [slotExpOf] using hnone
  rw [hm]
  ac_rfl

theorem sourceSpecialization_exact_65_terms
    (C : MvPolynomial SlotVar Bool)
    (hzero : dropSlots C = 0)
    (hSlot : ∀ d ∈ C.support, (slotPart d).degree ≤ 1)
    (hTotal : C.totalDegree ≤ 2) :
    sourceSpecialization C =
      ∑ q ∈ Finset.univ,
        match q.1 with
        | none => MvPolynomial.C (C.coeff (slotExpOf q)) * actualSourceColumn q.2
        | some j => MvPolynomial.C (C.coeff (slotExpOf q)) *
            (actualSourceColumn q.2 * X j) := by
  conv_lhs => rw [source_polynomial_exact_65_term_decomposition C hzero hSlot hTotal]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rcases q with ⟨r, i⟩
  cases r with
  | none =>
      simpa using
        sourceSpecialization_monomial_none i (C.coeff (slotExpOf (none, i)))
  | some j =>
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        sourceSpecialization_monomial_some j i (C.coeff (slotExpOf (some j, i)))

#print axioms source_polynomial_exact_65_term_decomposition
#print axioms sourceSpecialization_exact_65_terms

theorem dualFunctional_zero : dualFunctional (0 : MvPolynomial (Fin 4) Bool) = 0 := by
  simp [dualFunctional, dualExponents]

theorem dualFunctional_add (p q : MvPolynomial (Fin 4) Bool) :
    dualFunctional (p + q) = dualFunctional p + dualFunctional q := by
  simp [dualFunctional, dualExponents, MvPolynomial.coeff_add] <;> ac_rfl

theorem dualFunctional_C_mul (c : Bool) (p : MvPolynomial (Fin 4) Bool) :
    dualFunctional (MvPolynomial.C c * p) = c * dualFunctional p := by
  cases c with
  | false =>
      rw [← Bool.zero_eq_false, MvPolynomial.C_0, zero_mul, dualFunctional_zero, zero_mul]
  | true =>
      rw [← Bool.one_eq_true, MvPolynomial.C_1, one_mul, one_mul]

theorem dualFunctional_sum {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial (Fin 4) Bool) :
    dualFunctional (∑ a ∈ s, f a) = ∑ a ∈ s, dualFunctional (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualFunctional_zero]
  | @insert a s ha ih => simp [ha, ih, dualFunctional_add]

theorem ordinary_degree_two_linear_slot_lower_bound
    (C : MvPolynomial SlotVar Bool)
    (hzero : dropSlots C = 0)
    (hSlot : ∀ d ∈ C.support, (slotPart d).degree ≤ 1)
    (hTotal : C.totalDegree ≤ 2)
    (hone : sourceSpecialization C = 1) : False := by
  have hdecomp := sourceSpecialization_exact_65_terms C hzero hSlot hTotal
  rw [hdecomp] at hone
  have hdual := congrArg dualFunctional hone
  rw [dualFunctional_one] at hdual
  have hsum :
      dualFunctional
        (∑ q ∈ Finset.univ,
          match q.1 with
          | none => MvPolynomial.C (C.coeff (slotExpOf q)) * actualSourceColumn q.2
          | some j => MvPolynomial.C (C.coeff (slotExpOf q)) *
              (actualSourceColumn q.2 * X j)) = 0 := by
    rw [dualFunctional_sum]
    apply Finset.sum_eq_zero
    intro q hq
    rcases q with ⟨r, i⟩
    cases r with
    | none =>
        rw [dualFunctional_C_mul, dualFunctional_all_source_columns]
        cases C.coeff (slotExpOf (none, i)) <;>
          simp [Bool.mul_eq_and, Bool.zero_eq_false]
    | some j =>
        rw [dualFunctional_C_mul, dualFunctional_all_x_times_columns]
        cases C.coeff (slotExpOf (some j, i)) <;>
          simp [Bool.mul_eq_and, Bool.zero_eq_false]
  rw [hsum] at hdual
  rw [Bool.zero_eq_false] at hdual
  cases hdual

#print axioms ordinary_degree_two_linear_slot_lower_bound

theorem slotPart_degree_le_full_degree (d : SlotExp) :
    (slotPart d).degree ≤ d.degree := by
  rw [slotExp_degree_parts]
  omega

theorem slotPart_degree_le_totalDegree
    (C : MvPolynomial SlotVar Bool) {d : SlotExp} (hd : d ∈ C.support) :
    (slotPart d).degree ≤ C.totalDegree := by
  calc
    (slotPart d).degree ≤ d.degree := slotPart_degree_le_full_degree d
    _ ≤ C.totalDegree := by
      have h := MvPolynomial.le_totalDegree hd
      rw [Finsupp.sum_fintype _ _ (by intro; rfl)] at h
      simpa [Finsupp.degree_eq_sum] using h

theorem ordinary_degree_one_no_certificate
    (C : MvPolynomial SlotVar Bool)
    (hzero : dropSlots C = 0)
    (hTotal : C.totalDegree ≤ 1)
    (hone : sourceSpecialization C = 1) : False := by
  apply ordinary_degree_two_linear_slot_lower_bound C hzero
    (fun d hd => (slotPart_degree_le_totalDegree C hd).trans hTotal)
  · omega
  · exact hone

def boolToZMod2 : Bool →+* ZMod 2 where
  toFun b := if b then 1 else 0
  map_one' := by rfl
  map_mul' a b := by
    cases a <;> cases b <;>
      first
      | rfl
      | norm_num [Bool.mul_eq_and, Bool.zero_eq_false, Bool.one_eq_true]
  map_zero' := by rfl
  map_add' a b := by
    cases a <;> cases b <;>
      first
      | rfl
      | norm_num [Bool.add_eq_xor, Bool.zero_eq_false, Bool.one_eq_true, ZMod.natCast_self]

theorem boolToZMod2_bijective : Function.Bijective boolToZMod2 := by
  constructor
  · intro a b hab
    cases a <;> cases b <;> simp [boolToZMod2] at hab ⊢
  · intro z
    fin_cases z
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

noncomputable def boolRingEquivZMod2 : Bool ≃+* ZMod 2 :=
  RingEquiv.ofBijective boolToZMod2 boolToZMod2_bijective

#print axioms boolRingEquivZMod2

noncomputable def zmodToBool : ZMod 2 →+* Bool :=
  boolRingEquivZMod2.symm.toRingHom

theorem monomial4_eq_X_pow (a b c d : ℕ) :
    monomial4 a b c d = X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d := by
  simp only [monomial4, exponent4]
  rw [MvPolynomial.monomial_add_single, MvPolynomial.monomial_add_single,
    MvPolynomial.monomial_add_single]
  rw [← MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [← Bool.one_eq_true, MvPolynomial.C_1, one_mul]

def nativeToSlotVar (i : Fin 13) : SlotVar :=
  match i.val with
  | 0 => Sum.inl 0
  | 1 => Sum.inl 1
  | 2 => Sum.inl 2
  | 3 => Sum.inl 3
  | 4 => Sum.inr 0
  | 5 => Sum.inr 1
  | 6 => Sum.inr 2
  | 7 => Sum.inr 3
  | 8 => Sum.inr 4
  | 9 => Sum.inr 5
  | 10 => Sum.inr 6
  | 11 => Sum.inr 7
  | 12 => Sum.inr 8
  | _ => Sum.inl 0

noncomputable def boolMappedDegreeTwoSource : MvPolynomial SlotVar Bool :=
  MvPolynomial.rename nativeToSlotVar
    (MvPolynomial.map zmodToBool nativeSourcePolynomial)

theorem nativeSubstitution_bool_agrees (i : Fin 13) :
    sourceVariableValue (nativeToSlotVar i) =
      MvPolynomial.map zmodToBool (nativeSlotSubstitution i) := by
  fin_cases i <;>
    simp [nativeToSlotVar, sourceVariableValue, nativeSlotSubstitution, zmodToBool,
      sx, sy, su, sv, sA, sB, sP, sQ, actualSourceColumn,
      monomial4_eq_X_pow, exponent4, MvPolynomial.C_1,
      Bool.zero_eq_false, Bool.one_eq_true] <;>
    ring_nf

theorem boolMappedDegreeTwoSource_specializes_to_one :
    sourceSpecialization boolMappedDegreeTwoSource = 1 := by
  have hmap :
      MvPolynomial.map zmodToBool
          (MvPolynomial.aeval nativeSlotSubstitution nativeSourcePolynomial) = 1 := by
    simpa using congrArg (MvPolynomial.map zmodToBool) nativeCertificate_specializes_to_one
  have hmapEval :
      MvPolynomial.eval₂Hom
          ((MvPolynomial.C : Bool →+* MvPolynomial (Fin 4) Bool).comp zmodToBool)
          (fun i => MvPolynomial.map zmodToBool (nativeSlotSubstitution i))
          nativeSourcePolynomial = 1 := by
    rw [MvPolynomial.aeval_eq_eval₂Hom] at hmap
    rw [MvPolynomial.map_eval₂Hom] at hmap
    rw [MvPolynomial.algebraMap_eq] at hmap
    rw [MvPolynomial.map_comp_C] at hmap
    exact hmap
  have heval :
      MvPolynomial.aeval
          (fun i => MvPolynomial.map zmodToBool (nativeSlotSubstitution i))
          (MvPolynomial.map zmodToBool nativeSourcePolynomial) = 1 := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
    exact hmapEval
  have hvars :
      sourceVariableValue ∘ nativeToSlotVar =
        fun i => MvPolynomial.map zmodToBool (nativeSlotSubstitution i) := by
    funext i
    exact nativeSubstitution_bool_agrees i
  change MvPolynomial.aeval sourceVariableValue
      (MvPolynomial.rename nativeToSlotVar
        (MvPolynomial.map zmodToBool nativeSourcePolynomial)) = 1
  rw [MvPolynomial.aeval_rename, hvars]
  exact heval

#print axioms boolMappedDegreeTwoSource_specializes_to_one

noncomputable def boolMappedDegreeThreeSource : MvPolynomial SlotVar Bool :=
  MvPolynomial.rename nativeToSlotVar
    (MvPolynomial.map zmodToBool degreeThreeSourcePolynomial)

theorem boolMappedDegreeThreeSource_specializes_to_one :
    sourceSpecialization boolMappedDegreeThreeSource = 1 := by
  have hmap :
      MvPolynomial.map zmodToBool
          (MvPolynomial.aeval nativeSlotSubstitution degreeThreeSourcePolynomial) = 1 := by
    simpa using congrArg (MvPolynomial.map zmodToBool) degreeThreeCertificate_specializes_to_one
  have hmapEval :
      MvPolynomial.eval₂Hom
          ((MvPolynomial.C : Bool →+* MvPolynomial (Fin 4) Bool).comp zmodToBool)
          (fun i => MvPolynomial.map zmodToBool (nativeSlotSubstitution i))
          degreeThreeSourcePolynomial = 1 := by
    rw [MvPolynomial.aeval_eq_eval₂Hom] at hmap
    rw [MvPolynomial.map_eval₂Hom] at hmap
    rw [MvPolynomial.algebraMap_eq] at hmap
    rw [MvPolynomial.map_comp_C] at hmap
    exact hmap
  have heval :
      MvPolynomial.aeval
          (fun i => MvPolynomial.map zmodToBool (nativeSlotSubstitution i))
          (MvPolynomial.map zmodToBool degreeThreeSourcePolynomial) = 1 := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
    exact hmapEval
  have hvars :
      sourceVariableValue ∘ nativeToSlotVar =
        fun i => MvPolynomial.map zmodToBool (nativeSlotSubstitution i) := by
    funext i
    exact nativeSubstitution_bool_agrees i
  change MvPolynomial.aeval sourceVariableValue
      (MvPolynomial.rename nativeToSlotVar
        (MvPolynomial.map zmodToBool degreeThreeSourcePolynomial)) = 1
  rw [MvPolynomial.aeval_rename, hvars]
  exact heval

theorem totalDegree_map_zmodToBool (p : MvPolynomial (Fin 13) (ZMod 2)) :
    (MvPolynomial.map zmodToBool p).totalDegree = p.totalDegree := by
  have hinj : Function.Injective zmodToBool := boolRingEquivZMod2.symm.injective
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective p hinj]

theorem boolMappedDegreeTwo_totalDegree_le_two :
    boolMappedDegreeTwoSource.totalDegree ≤ 2 := by
  unfold boolMappedDegreeTwoSource
  calc
    _ ≤ (MvPolynomial.map zmodToBool nativeSourcePolynomial).totalDegree :=
      MvPolynomial.totalDegree_rename_le _ _
    _ = nativeSourcePolynomial.totalDegree := totalDegree_map_zmodToBool _
    _ ≤ 2 := nativeSource_totalDegree_le_two

theorem boolMappedDegreeThree_totalDegree_le_three :
    boolMappedDegreeThreeSource.totalDegree ≤ 3 := by
  unfold boolMappedDegreeThreeSource
  calc
    _ ≤ (MvPolynomial.map zmodToBool degreeThreeSourcePolynomial).totalDegree :=
      MvPolynomial.totalDegree_rename_le _ _
    _ = degreeThreeSourcePolynomial.totalDegree := totalDegree_map_zmodToBool _
    _ ≤ 3 := degreeThreeSource_totalDegree_le_three

#print axioms boolMappedDegreeThreeSource_specializes_to_one
#print axioms boolMappedDegreeTwo_totalDegree_le_two
#print axioms boolMappedDegreeThree_totalDegree_le_three

theorem boolMappedDegreeTwo_dropSlots_zero :
    dropSlots boolMappedDegreeTwoSource = 0 := by
  simp [dropSlots, MvPolynomial.killCompl, boolMappedDegreeTwoSource,
    nativeSourcePolynomial, nativeToSlotVar, zmodToBool]

theorem boolMappedDegreeThree_dropSlots_zero :
    dropSlots boolMappedDegreeThreeSource = 0 := by
  simp [dropSlots, MvPolynomial.killCompl, boolMappedDegreeThreeSource,
    degreeThreeSourcePolynomial, nativeToSlotVar, zmodToBool]

#print axioms ordinary_degree_one_no_certificate
#print axioms boolMappedDegreeTwo_dropSlots_zero
#print axioms boolMappedDegreeThree_dropSlots_zero




open MvPolynomial
noncomputable section


theorem hasSlotDegreeAtMostOne_add {p q : SlotPoly}
    (hp : HasSlotDegreeAtMostOne p) (hq : HasSlotDegreeAtMostOne q) :
    HasSlotDegreeAtMostOne (p + q) := by
  intro d hd
  have hd' := MvPolynomial.support_add hd
  rcases Finset.mem_union.mp hd' with h | h
  · exact hp d h
  · exact hq d h

theorem slotPart_single_inr (i : Fin 13) :
    slotPart (Finsupp.single (Sum.inr i) 1) = Finsupp.single i 1 := by
  ext j
  by_cases h : i = j
  · subst j
    simp [slotPart, Finsupp.comapDomain]
  · simp [slotPart, Finsupp.comapDomain, h]

theorem slotPart_single_inl (i : Fin 4) :
    slotPart (Finsupp.single (Sum.inl i) 1) = 0 := by
  ext j
  simp [slotPart, Finsupp.comapDomain]

theorem slotPart_add (d e : SlotExp) :
    slotPart (d + e) = slotPart d + slotPart e := by
  ext i
  simp [slotPart, Finsupp.comapDomain]

theorem slotPart_single_clause_degree_one (i : Fin 13) :
    (slotPart (Finsupp.single (Sum.inr i) 1)).degree ≤ 1 := by
  rw [slotPart_single_inr]
  simp

theorem slotPart_orig_clause_degree_one (i : Fin 4) (j : Fin 13) :
    (slotPart (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1)).degree ≤ 1 := by
  rw [slotPart_add, slotPart_single_inl, slotPart_single_inr]
  simp

theorem slotPart_two_orig_clause_degree_one (i j : Fin 4) (k : Fin 13) :
    (slotPart (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 +
      Finsupp.single (Sum.inr k) 1)).degree ≤ 1 := by
  rw [slotPart_add, slotPart_add, slotPart_single_inl, slotPart_single_inl,
    slotPart_single_inr]
  simp

theorem monomial_hasSlotDegreeAtMostOne (e : SlotExp)
    (he : (slotPart e).degree ≤ 1) :
    HasSlotDegreeAtMostOne (MvPolynomial.monomial e true) := by
  intro d hd
  have hde : d = e := by
    simpa [MvPolynomial.support_monomial] using hd
  simpa [hde] using he

theorem monomial_single_clause_hasSlotDegreeAtMostOne (i : Fin 13) :
    HasSlotDegreeAtMostOne (MvPolynomial.monomial (Finsupp.single (Sum.inr i) 1) true) :=
  monomial_hasSlotDegreeAtMostOne _ (slotPart_single_clause_degree_one i)

theorem monomial_orig_clause_hasSlotDegreeAtMostOne (i : Fin 4) (j : Fin 13) :
    HasSlotDegreeAtMostOne
      (MvPolynomial.monomial
        (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) true) :=
  monomial_hasSlotDegreeAtMostOne _ (slotPart_orig_clause_degree_one i j)

theorem monomial_two_orig_clause_hasSlotDegreeAtMostOne
    (i j : Fin 4) (k : Fin 13) :
    HasSlotDegreeAtMostOne
      (MvPolynomial.monomial
        (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 +
          Finsupp.single (Sum.inr k) 1) true) :=
  monomial_hasSlotDegreeAtMostOne _ (slotPart_two_orig_clause_degree_one i j k)

theorem monomial_single_eq_X (i : SlotVar) :
    (MvPolynomial.monomial (Finsupp.single i 1) true : SlotPoly) = X i := by
  rw [← MvPolynomial.C_mul_X_eq_monomial]
  rw [← Bool.one_eq_true, MvPolynomial.C_1, one_mul]

theorem monomial_two_single_eq_X_mul_X (i j : SlotVar) :
    (MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) true : SlotPoly) =
      X i * X j := by
  rw [MvPolynomial.monomial_add_single, monomial_single_eq_X]
  simp

theorem monomial_three_single_eq_X_mul_X_mul_X (i j k : SlotVar) :
    (MvPolynomial.monomial
        (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) true : SlotPoly) =
      (X i * X j) * X k := by
  rw [MvPolynomial.monomial_add_single, monomial_two_single_eq_X_mul_X]
  simp

theorem hasSlotDegreeAtMostOne_X_clause (i : Fin 13) :
    HasSlotDegreeAtMostOne (X (Sum.inr i) : SlotPoly) := by
  rw [← monomial_single_eq_X]
  exact monomial_single_clause_hasSlotDegreeAtMostOne i

theorem hasSlotDegreeAtMostOne_orig_mul_clause (i : Fin 4) (j : Fin 13) :
    HasSlotDegreeAtMostOne (X (Sum.inl i) * X (Sum.inr j) : SlotPoly) := by
  rw [← monomial_two_single_eq_X_mul_X]
  exact monomial_orig_clause_hasSlotDegreeAtMostOne i j

theorem hasSlotDegreeAtMostOne_two_orig_mul_clause
    (i j : Fin 4) (k : Fin 13) :
    HasSlotDegreeAtMostOne ((X (Sum.inl i) * X (Sum.inl j)) * X (Sum.inr k) : SlotPoly) := by
  rw [← monomial_three_single_eq_X_mul_X_mul_X]
  exact monomial_two_orig_clause_hasSlotDegreeAtMostOne i j k

def degreeThreeBoolExplicit : SlotPoly :=
  X (Sum.inr 0) + X (Sum.inl 2) * X (Sum.inr 1) + X (Sum.inr 2) +
    X (Sum.inl 0) * X (Sum.inr 3) +
    (X (Sum.inl 0) * X (Sum.inl 2)) * X (Sum.inr 4) +
    X (Sum.inl 0) * X (Sum.inr 5) + X (Sum.inr 6) +
    X (Sum.inl 2) * X (Sum.inr 7) + X (Sum.inr 8)

theorem boolMappedDegreeThreeSource_eq_explicit :
    boolMappedDegreeThreeSource = degreeThreeBoolExplicit := by
  simp [boolMappedDegreeThreeSource, degreeThreeBoolExplicit,
    degreeThreeSourcePolynomial, nativeToSlotVar, zmodToBool]

theorem degreeThreeBoolExplicit_hasSlotDegreeAtMostOne :
    HasSlotDegreeAtMostOne degreeThreeBoolExplicit := by
  unfold degreeThreeBoolExplicit
  repeat' apply hasSlotDegreeAtMostOne_add
  · exact hasSlotDegreeAtMostOne_X_clause 0
  · exact hasSlotDegreeAtMostOne_orig_mul_clause 2 1
  · exact hasSlotDegreeAtMostOne_X_clause 2
  · exact hasSlotDegreeAtMostOne_orig_mul_clause 0 3
  · exact hasSlotDegreeAtMostOne_two_orig_mul_clause 0 2 4
  · exact hasSlotDegreeAtMostOne_orig_mul_clause 0 5
  · exact hasSlotDegreeAtMostOne_X_clause 6
  · exact hasSlotDegreeAtMostOne_orig_mul_clause 2 7
  · exact hasSlotDegreeAtMostOne_X_clause 8

theorem boolMappedDegreeThreeSource_hasSlotDegreeAtMostOne :
    HasSlotDegreeAtMostOne boolMappedDegreeThreeSource := by
  rw [boolMappedDegreeThreeSource_eq_explicit]
  exact degreeThreeBoolExplicit_hasSlotDegreeAtMostOne

theorem linearSlot_degree_three_exact :
    (∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧
        C.totalDegree ≤ 3 ∧ HasSlotDegreeAtMostOne C) ∧
    (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 2 → HasSlotDegreeAtMostOne C → False) := by
  constructor
  · refine ⟨boolMappedDegreeThreeSource, ?_⟩
    exact ⟨boolMappedDegreeThree_dropSlots_zero,
      boolMappedDegreeThreeSource_specializes_to_one,
      boolMappedDegreeThree_totalDegree_le_three,
      boolMappedDegreeThreeSource_hasSlotDegreeAtMostOne⟩
  · intro C hzero hone hdegree hlinear
    exact ordinary_degree_two_linear_slot_lower_bound C hzero hlinear hdegree hone

theorem nonlinearDegreeTwo_not_slotLinear :
    ¬ HasSlotDegreeAtMostOne boolMappedDegreeTwoSource := by
  intro hlin
  exact ordinary_degree_two_linear_slot_lower_bound
    boolMappedDegreeTwoSource boolMappedDegreeTwo_dropSlots_zero hlin
    boolMappedDegreeTwo_totalDegree_le_two
    boolMappedDegreeTwoSource_specializes_to_one

theorem unrestrictedSlot_degree_two_exact :
    (∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧ C.totalDegree ≤ 2) ∧
    (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 1 → False) := by
  constructor
  · exact ⟨boolMappedDegreeTwoSource,
      boolMappedDegreeTwo_dropSlots_zero,
      boolMappedDegreeTwoSource_specializes_to_one,
      boolMappedDegreeTwo_totalDegree_le_two⟩
  · intro C hzero hone hdegree
    exact ordinary_degree_one_no_certificate C hzero hdegree hone

theorem cartesian_slot_separation_exact :
    ((∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧
        C.totalDegree ≤ 3 ∧ HasSlotDegreeAtMostOne C) ∧
      (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 2 → HasSlotDegreeAtMostOne C → False)) ∧
    ((∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧ C.totalDegree ≤ 2) ∧
      (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 1 → False)) :=
  ⟨linearSlot_degree_three_exact, unrestrictedSlot_degree_two_exact⟩

#print axioms boolMappedDegreeThreeSource_hasSlotDegreeAtMostOne
#print axioms linearSlot_degree_three_exact
#print axioms unrestrictedSlot_degree_two_exact
#print axioms cartesian_slot_separation_exact



theorem solution :
    ((∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧
        C.totalDegree ≤ 3 ∧ HasSlotDegreeAtMostOne C) ∧
      (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 2 → HasSlotDegreeAtMostOne C → False)) ∧
    ((∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧ C.totalDegree ≤ 2) ∧
      (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 1 → False)) := by
  exact cartesian_slot_separation_exact

#print axioms _root_.solution
