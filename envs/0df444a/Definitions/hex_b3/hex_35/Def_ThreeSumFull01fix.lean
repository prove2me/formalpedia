-- Prove2me | Definitions.hex_b3.hex_35.Def_ThreeSumFull01fix
-- name    : ThreeSumFull01fix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:07:50.502822+00:00
-- url     : https://prove2.me/theorems/b335db3e-87e7-54b3-8fac-d98b365a49a8
-- title:
--   ThreeSum full closure chunk 01 fix
-- statement:
--   ThreeSum full-closure chunk 01 corrected-import fix after ThreeSumFull01 job 350c1bfd FAILED terminal (unknown import Definitions.Def_ThreeSumFull_00; stripped published name is ThreeSumFull00, theorem fc75b78a per run95). Cont lane 52358ab1 staged chunk_01fix_staging/chunk_01fix.lean with L1 import Definitions.Def_ThreeSumFull00 (gate verified: differs from EXIT0 original chunk_01 sha 43d4de45, build exit 0 wall 196s per chunk_01.json/build_fc01.log, on L1 only; sandbox Def_ThreeSumFull00.lean byte-identical to published chunk_00 sha 06ef5f39). 0 bans incl comments; fresh stripped name ThreeSumFull01fix (burned ThreeSumFull01 never reused). Full02 only after this fix PUBLISHES and is restaged to import Def_ThreeSumFull01fix.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/wave6/threesum/fullclosure_lane/chunk_01fix_staging/chunk_01fix.lean (gate run103).

import Definitions.hex_fc.hex_75.Def_ThreeSumFull00
import Mathlib
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.ByContra
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.KaratsubaBounds (from Submission/Submission/ThreeSum/KaratsubaBounds.lean) -/

/-! # Coefficient and intermediate-value bounds for the array realization -/

namespace ThreeSum.Karatsuba

open Polynomial
open scoped BigOperators

@[simp] theorem asPolynomial_coeff (as : List ℤ) (j : ℕ) :
    (asPolynomial as).coeff j = as.getD j 0 := by
  induction as generalizing j with
  | nil => simp [asPolynomial]
  | cons a as ih =>
    cases j with
    | zero => simp [asPolynomial]
    | succ j =>
      rw [asPolynomial, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul, ih]
      simp

@[simp] theorem plus_getD (as bs : List ℤ) (j : ℕ) :
    (plus as bs).getD j 0 = as.getD j 0 + bs.getD j 0 := by
  simpa only [asPolynomial_coeff, Polynomial.coeff_add] using
    congrArg (fun p : Polynomial ℤ => p.coeff j) (asPolynomial_plus as bs)

@[simp] theorem minus_getD (as bs : List ℤ) (j : ℕ) :
    (minus as bs).getD j 0 = as.getD j 0 - bs.getD j 0 := by
  simpa only [asPolynomial_coeff, Polynomial.coeff_sub] using
    congrArg (fun p : Polynomial ℤ => p.coeff j) (asPolynomial_minus as bs)

def CoeffBound (as : List ℤ) (U : ℤ) : Prop := ∀ j, |as.getD j 0| ≤ U

theorem coeffBound_nonneg {as : List ℤ} {U : ℤ} (h : CoeffBound as U) : 0 ≤ U :=
  (abs_nonneg _).trans (h 0)

theorem CoeffBound.of_mem {as : List ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hm : ∀ x ∈ as, |x| ≤ U) : CoeffBound as U := by
  intro j
  by_cases hj : j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact hm _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega), abs_zero]
    exact hU

theorem CoeffBound.mem {as : List ℤ} {U x : ℤ} (h : CoeffBound as U)
    (hx : x ∈ as) : |x| ≤ U := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simpa only [List.getD_eq_getElem _ _ hj] using h j

theorem CoeffBound.take {as : List ℤ} {U : ℤ} (h : CoeffBound as U) (n : ℕ) :
    CoeffBound (as.take n) U :=
  .of_mem (coeffBound_nonneg h) (fun x hx => h.mem (List.mem_of_mem_take hx))

theorem CoeffBound.drop {as : List ℤ} {U : ℤ} (h : CoeffBound as U) (n : ℕ) :
    CoeffBound (as.drop n) U :=
  .of_mem (coeffBound_nonneg h) (fun x hx => h.mem (List.mem_of_mem_drop hx))

theorem CoeffBound.plus {as bs : List ℤ} {U V : ℤ}
    (ha : CoeffBound as U) (hb : CoeffBound bs V) : CoeffBound (plus as bs) (U + V) := by
  intro j
  rw [plus_getD]
  exact (abs_add_le _ _).trans (add_le_add (ha j) (hb j))

theorem CoeffBound.minus {as bs : List ℤ} {U V : ℤ}
    (ha : CoeffBound as U) (hb : CoeffBound bs V) : CoeffBound (minus as bs) (U + V) := by
  intro j
  rw [minus_getD]
  exact (abs_sub _ _).trans (add_le_add (ha j) (hb j))

theorem product_coeff_zero {as bs : List ℤ} {n j : ℕ}
    (ha : as.length ≤ n) (hb : bs.length ≤ n) (hj : 2 * n ≤ j) :
    (asPolynomial as * asPolynomial bs).coeff j = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hpa : n ≤ p.1
  · rw [asPolynomial_coeff, List.getD_eq_default _ _ (ha.trans hpa), zero_mul]
  · have hpb : n ≤ p.2 := by omega
    rw [asPolynomial_coeff bs, List.getD_eq_default _ _ (hb.trans hpb), mul_zero]

/-- All true product coefficients have a polynomial value bound, including
the implicit zeros outside the stored output. -/
theorem product_coeff_bound {as bs : List ℤ} {n : ℕ} {U : ℤ}
    (ha : as.length ≤ n) (hb : bs.length ≤ n)
    (hA : CoeffBound as U) (hB : CoeffBound bs U) (j : ℕ) :
    |(asPolynomial as * asPolynomial bs).coeff j| ≤ 2 * (n : ℤ) * U ^ 2 := by
  have hU : 0 ≤ U := coeffBound_nonneg hA
  by_cases hj : 2 * n ≤ j
  · rw [product_coeff_zero ha hb hj, abs_zero]
    positivity
  · have hj' : j + 1 ≤ 2 * n := by omega
    rw [Polynomial.coeff_mul]
    calc
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
          |(asPolynomial as).coeff p.1 * (asPolynomial bs).coeff p.2| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal j, U ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [abs_mul, asPolynomial_coeff, asPolynomial_coeff, pow_two]
        exact mul_le_mul (hA p.1) (hB p.2) (abs_nonneg _) hU
      _ = (j + 1 : ℕ) * U ^ 2 := by simp
      _ ≤ 2 * (n : ℤ) * U ^ 2 := by
        have hjR : (j + 1 : ℕ) ≤ (2 * (n : ℤ)) := by exact_mod_cast hj'
        exact mul_le_mul_of_nonneg_right hjR (sq_nonneg U)

theorem multiply_coeffBound {as bs : List ℤ} {k : ℕ} {U : ℤ}
    (ha : as.length ≤ 2 ^ k) (hb : bs.length ≤ 2 ^ k)
    (hA : CoeffBound as U) (hB : CoeffBound bs U) :
    CoeffBound (multiply k as bs) (2 * (2 ^ k : ℕ) * U ^ 2) := by
  intro j
  rw [← asPolynomial_coeff, multiply_correct k as bs ha hb]
  exact product_coeff_bound ha hb hA hB j

end ThreeSum.Karatsuba
end

section
/-! unit: Submission.ThreeSum.Balancing (from Submission/Submission/ThreeSum/Balancing.lean) -/

/-! # An exact global offset chosen by a cyclic correlation -/

namespace ThreeSum.Balancing

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

def correlation (F H : G → ℕ) (d : G) : ℕ := ∑ k, F k * H (k - d)

theorem sum_correlation (F H : G → ℕ) :
    (∑ d, correlation F H d) = (∑ k, F k) * (∑ k, H k) := by
  unfold correlation
  rw [sum_comm]
  simp only [← mul_sum]
  have hshift (k : G) : (∑ d, H (k - d)) = ∑ d, H d := by
    exact Equiv.sum_comp (Equiv.subLeft k) H
  simp_rw [hshift]
  exact (sum_mul ..).symm

/-- The mean is exact for every table, with no hash-uniformity assumption. -/
theorem exists_balanced_offset (F H : G → ℕ) :
    ∃ d, Fintype.card G * correlation F H d ≤ (∑ k, F k) * (∑ k, H k) := by
  by_contra! h
  have hs : (∑ _d : G, (∑ k, F k) * (∑ k, H k)) <
      ∑ d, Fintype.card G * correlation F H d := by
    exact sum_lt_sum_of_nonempty (by simp) (by simpa using h)
  simp only [sum_const, nsmul_eq_mul, card_univ, ← mul_sum, sum_correlation] at hs
  exact (lt_irrefl _ hs)

/-- An actual finite minimum search, using the supplied order for ties. -/
def chooseOffset [Inhabited G] (keys : List G) (F H : G → ℕ) : G :=
  (keys.argmin (correlation F H)).getD default

theorem chooseOffset_le [Inhabited G] (keys : List G) (F H : G → ℕ)
    {d : G} (hd : d ∈ keys) :
    correlation F H (chooseOffset keys F H) ≤ correlation F H d := by
  unfold chooseOffset
  cases h : keys.argmin (correlation F H) with
  | none => have := List.argmin_eq_none.mp h; simp_all
  | some v =>
    simp only [Option.getD_some]
    exact List.le_of_mem_argmin (f := correlation F H) hd
      (by simpa only [Option.mem_def] using h)

theorem chooseOffset_balanced [Inhabited G] (keys : List G) (hall : ∀ d, d ∈ keys)
    (F H : G → ℕ) :
    Fintype.card G * correlation F H (chooseOffset keys F H) ≤
      (∑ k, F k) * (∑ k, H k) := by
  obtain ⟨d, hd⟩ := exists_balanced_offset F H
  exact (Nat.mul_le_mul_left _ (chooseOffset_le keys F H (hall d))).trans hd

end ThreeSum.Balancing
end

section
/-! unit: Submission.ThreeSum.Histograms (from Submission/Submission/ThreeSum/Histograms.lean) -/

/-!
# Exact histogram and correlation counts

All weights are natural multiplicities.  In particular, raw A incidences and
repeated selected-map occurrences need not be deduplicated to use these
identities. The common offset is chosen from the actual key histograms.
-/

namespace ThreeSum.Histograms

open Finset
open scoped BigOperators

variable {ι τ ν G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def histogram (I : Finset ι) (key : ι → G) (weight : ι → ℕ) (k : G) : ℕ :=
  ∑ i ∈ I, if key i = k then weight i else 0

theorem sum_histogram (I : Finset ι) (key : ι → G) (weight : ι → ℕ) :
    (∑ k, histogram I key weight k) = ∑ i ∈ I, weight i := by
  unfold histogram
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp

def pairMass (I : Finset ι) (J : Finset τ) (left : ι → G) (right : τ → G)
    (weightL : ι → ℕ) (weightR : τ → ℕ) (d : G) : ℕ :=
  ∑ i ∈ I, ∑ j ∈ J, if right j - left i = d then weightL i * weightR j else 0

theorem correlation_histograms (I : Finset ι) (J : Finset τ)
    (left : ι → G) (right : τ → G) (weightL : ι → ℕ) (weightR : τ → ℕ) (d : G) :
    Balancing.correlation (histogram J right weightR) (histogram I left weightL) d =
      pairMass I J left right weightL weightR d := by
  unfold Balancing.correlation histogram pairMass
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  have hinner (i : ι) :
      (∑ k : G, (if right j = k then weightR j else 0) *
        (if left i = k - d then weightL i else 0)) =
      if right j - left i = d then weightL i * weightR j else 0 := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    by_cases h : right j - left i = d
    · have h' : left i = right j - d := by exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using (sub_eq_iff_eq_add.mp h).symm)
      simp [h, h', Nat.mul_comm]
    · have h' : left i ≠ right j - d := by
        intro h'
        apply h
        rw [h']
        abel
      simp [h, h']
  simp_rw [hinner]

theorem pairMass_one_eq_card [DecidableEq ι] [DecidableEq τ]
    (I : Finset ι) (J : Finset τ) (left : ι → G) (right : τ → G) (d : G) :
    pairMass I J left right (fun _ => 1) (fun _ => 1) d =
      ((I ×ˢ J).filter fun p => right p.2 - left p.1 = d).card := by
  rw [Finset.card_eq_sum_ones, sum_filter, sum_product]
  simp [pairMass]

/-- The actual raw-incidence/output-key join obeys the exact balancing bound
for the selected offset, without an independent hash-uniformity premise. -/
theorem selected_pairMass_bound [Inhabited G]
    (keys : List G) (hkeys : ∀ d, d ∈ keys)
    (I : Finset ι) (J : Finset τ) (left : ι → G) (right : τ → G)
    (weightL : ι → ℕ) (weightR : τ → ℕ) :
    Fintype.card G * pairMass I J left right weightL weightR
      (Balancing.chooseOffset keys (histogram J right weightR) (histogram I left weightL)) ≤
        (∑ i ∈ I, weightL i) * (∑ j ∈ J, weightR j) := by
  have h := Balancing.chooseOffset_balanced keys hkeys
    (histogram J right weightR) (histogram I left weightL)
  rw [correlation_histograms, sum_histogram, sum_histogram] at h
  simpa only [Nat.mul_comm] using h

def tripleMass (A : Finset ι) (B : Finset τ) (C : Finset ν)
    (a : ι → G) (b : τ → G) (c : ν → G)
    (wa : ι → ℕ) (wb : τ → ℕ) (wc : ν → ℕ) : ℕ :=
  ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C,
    if a i + b j = c k then wa i * wb j * wc k else 0

/-- One B/C correlation is shared by every A value in the band. -/
theorem tripleMass_eq_histogram (A : Finset ι) (B : Finset τ) (C : Finset ν)
    (a : ι → G) (b : τ → G) (c : ν → G)
    (wa : ι → ℕ) (wb : τ → ℕ) (wc : ν → ℕ) :
    tripleMass A B C a b c wa wb wc =
      ∑ i ∈ A, wa i *
        Balancing.correlation (histogram C c wc) (histogram B b wb) (a i) := by
  unfold tripleMass
  apply sum_congr rfl
  intro i hi
  rw [correlation_histograms]
  unfold pairMass
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have heq : a i + b j = c k ↔ c k - b j = a i := by
    rw [sub_eq_iff_eq_add]
    exact eq_comm
  simp only [heq]
  split <;> simp_all [Nat.mul_assoc]

end ThreeSum.Histograms
end

section
/-! unit: Submission.ThreeSum.CyclicFold (from Submission/Submission/ThreeSum/CyclicFold.lean) -/

/-!
# Folding a dense polynomial product into a cyclic convolution

The product of two vectors of length at most `p` has only two possible
contributions to an output residue `r < p`: coefficients `r` and `r+p`.
The double sum below specifies the answer; the implementation obtains it
by one fast product and a linear pass over the output coefficients.
-/

namespace ThreeSum.CyclicFold

open Finset Polynomial Karatsuba
open scoped BigOperators

theorem asPolynomial_sum (as : List ℤ) (p : ℕ) (ha : as.length ≤ p) :
    asPolynomial as = ∑ i ∈ Finset.range p, monomial i (as.getD i 0) := by
  apply Polynomial.ext
  intro k
  simp only [asPolynomial_coeff, finsetSum_coeff, coeff_monomial]
  by_cases hk : k < p
  · simp [hk, eq_comm]
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [hk, eq_comm]

theorem product_coeff_double (as bs : List ℤ) (p : ℕ)
    (ha : as.length ≤ p) (hb : bs.length ≤ p) (r : ℕ) :
    (asPolynomial as * asPolynomial bs).coeff r =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
        if i + j = r then as.getD i 0 * bs.getD j 0 else 0 := by
  rw [asPolynomial_sum as p ha, asPolynomial_sum bs p hb]
  simp only [sum_mul_sum, finsetSum_coeff, monomial_mul_monomial, coeff_monomial]

theorem mod_indicator {p i j r : ℕ} (hi : i < p) (hj : j < p) (hr : r < p)
    (w : ℤ) :
    (if i + j = r then w else 0) + (if i + j = r + p then w else 0) =
      if (i + j) % p = r then w else 0 := by
  by_cases hsum : i + j < p
  · rw [Nat.mod_eq_of_lt hsum]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

def cyclic (p : ℕ) (as bs : List ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
    if (i + j) % p = r then as.getD i 0 * bs.getD j 0 else 0

theorem fold_product (as bs : List ℤ) (p r : ℕ)
    (ha : as.length ≤ p) (hb : bs.length ≤ p) (hr : r < p) :
    (asPolynomial as * asPolynomial bs).coeff r +
      (asPolynomial as * asPolynomial bs).coeff (r + p) = cyclic p as bs r := by
  rw [product_coeff_double as bs p ha hb, product_coeff_double as bs p ha hb]
  rw [← sum_add_distrib]
  unfold cyclic
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  exact mod_indicator (mem_range.mp hi) (mem_range.mp hj) hr _

def vector (p : ℕ) (f : ZMod p → ℕ) : List ℤ :=
  (List.range p).map fun (i : ℕ) => (f (i : ZMod p) : ℤ)

theorem vector_length (p : ℕ) (f : ZMod p → ℕ) : (vector p f).length = p := by
  simp [vector]

theorem vector_getD (p : ℕ) (f : ZMod p → ℕ) (i : ℕ) (hi : i < p) :
    (vector p f).getD i 0 = (f (i : ZMod p) : ℤ) := by
  rw [List.getD_eq_getElem (vector p f) 0 (by rw [vector_length]; exact hi)]
  simp only [vector, List.getElem_map, List.getElem_range]

theorem sum_range_zmod {p : ℕ} [NeZero p] (f : ZMod p → ℤ) :
    (∑ i ∈ Finset.range p, f (i : ZMod p)) = ∑ i : ZMod p, f i := by
  apply Finset.sum_bij (fun (i : ℕ) (_ : i ∈ Finset.range p) => (i : ZMod p))
  · intro i hi
    exact mem_univ _
  · intro i hi j hj heq
    have h := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using h
  · intro z hz
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro i hi
    rfl

theorem cyclic_correlation {p : ℕ} [NeZero p]
    (F H : ZMod p → ℕ) (r : ℕ) (hr : r < p) :
    cyclic p (vector p F) (vector p (fun z => H (-z))) r =
      (Balancing.correlation F H (r : ZMod p) : ℤ) := by
  have heq (i j : ℕ) : (i + j) % p = r ↔
      (i : ZMod p) + (j : ZMod p) = (r : ZMod p) := by
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  calc
    _ = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
        if (i : ZMod p) + (j : ZMod p) = (r : ZMod p)
        then (F (i : ZMod p) : ℤ) * (H (-(j : ZMod p)) : ℤ) else 0 := by
      unfold cyclic
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp only [vector_getD p F i (mem_range.mp hi),
        vector_getD p (fun z => H (-z)) j (mem_range.mp hj), heq]
    _ = ∑ i : ZMod p, ∑ j : ZMod p,
        if i + j = (r : ZMod p) then (F i : ℤ) * (H (-j) : ℤ) else 0 := by
      have hinner (i : ℕ) :
          (∑ j ∈ Finset.range p, if (i : ZMod p) + (j : ZMod p) = (r : ZMod p)
            then (F (i : ZMod p) : ℤ) * (H (-(j : ZMod p)) : ℤ) else 0) =
          ∑ j : ZMod p, if (i : ZMod p) + j = (r : ZMod p)
            then (F (i : ZMod p) : ℤ) * (H (-j) : ℤ) else 0 :=
        sum_range_zmod (fun j => if (i : ZMod p) + j = (r : ZMod p)
          then (F (i : ZMod p) : ℤ) * (H (-j) : ℤ) else 0)
      simp_rw [hinner]
      exact sum_range_zmod (fun i => ∑ j : ZMod p,
        if i + j = (r : ZMod p) then (F i : ℤ) * (H (-j) : ℤ) else 0)
    _ = ∑ i : ZMod p, (F i : ℤ) * (H (i - (r : ZMod p)) : ℤ) := by
      apply sum_congr rfl
      intro i hi
      have hj (j : ZMod p) : i + j = (r : ZMod p) ↔ j = (r : ZMod p) - i := by
        rw [eq_sub_iff_add_eq, add_comm]
      simp_rw [hj]
      simp
    _ = _ := by simp [Balancing.correlation]

theorem folded_correlation {p : ℕ} [NeZero p]
    (F H : ZMod p → ℕ) (r : ℕ) (hr : r < p) :
    (asPolynomial (vector p F) * asPolynomial (vector p (fun z => H (-z)))).coeff r +
      (asPolynomial (vector p F) * asPolynomial (vector p (fun z => H (-z)))).coeff (r+p) =
      (Balancing.correlation F H (r : ZMod p) : ℤ) := by
  rw [fold_product _ _ p r (le_of_eq (vector_length _ _))
    (le_of_eq (vector_length _ _)) hr]
  exact cyclic_correlation F H r hr

def padTo (n : ℕ) (as : List ℤ) : List ℤ :=
  as ++ List.replicate (n - as.length) 0

theorem padTo_length (n : ℕ) (as : List ℤ) (ha : as.length ≤ n) :
    (padTo n as).length = n := by
  simp [padTo, Nat.add_sub_of_le ha]

@[simp] theorem asPolynomial_replicate_zero (n : ℕ) :
    asPolynomial (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [asPolynomial]
  | succ n ih => simp [List.replicate_succ, asPolynomial, ih]

theorem asPolynomial_padTo (n : ℕ) (as : List ℤ) :
    asPolynomial (padTo n as) = asPolynomial as := by
  rw [asPolynomial_split as.length]
  simp [padTo]

theorem coeffBound_padTo {as : List ℤ} {U : ℤ} (h : CoeffBound as U) (n : ℕ) :
    CoeffBound (padTo n as) U := by
  intro j
  rw [← asPolynomial_coeff, asPolynomial_padTo, asPolynomial_coeff]
  exact h j

theorem padded_folded_correlation {p : ℕ} [NeZero p]
    (F H : ZMod p → ℕ) (n r : ℕ) (hr : r < p) :
    (asPolynomial (padTo n (vector p F)) *
      asPolynomial (padTo n (vector p (fun z => H (-z))))).coeff r +
    (asPolynomial (padTo n (vector p F)) *
      asPolynomial (padTo n (vector p (fun z => H (-z))))).coeff (r+p) =
      (Balancing.correlation F H (r : ZMod p) : ℤ) := by
  simp only [asPolynomial_padTo]
  exact folded_correlation F H r hr

end ThreeSum.CyclicFold
end

section
/-! unit: Submission.ThreeSum.LightResidueHistogram (from Submission/Submission/ThreeSum/LightResidueHistogram.lean) -/

/-!
# Original integers to a padded signed histogram

The executable procedure first computes canonical residues of the signed
original integers and then fills the entire requested histogram capacity.
Its postcondition is the precise padded polynomial vector consumed by the
verified cyclic-convolution routine. Repeated input values remain distinct
incidences and contribute their full multiplicity.
-/

namespace ThreeSum.LightResidueHistogram

open Light Finset ThreeSum.LightResidues ThreeSum.LightHistogram
open ThreeSum.CyclicFold ThreeSum.Karatsuba

variable {lim : Limits} {P : Program} {d : ℕ}

def signedHistogram (p : ℕ) (c : ℤ) (values : ℕ → ℤ) (n : ℕ) (z : ZMod p) : ℕ :=
  Histograms.histogram (Finset.range n) (fun i => ((c * values i : ℤ) : ZMod p))
    (fun _ => 1) z

/-- Negating the original integers supplies the reversal needed by a
correlation, without a separate reverse-array operation. -/
theorem signedHistogram_neg (p : ℕ) (values : ℕ → ℤ) (n : ℕ) (z : ZMod p) :
    signedHistogram p (-1) values n z = signedHistogram p 1 values n (-z) := by
  simp only [signedHistogram, Histograms.histogram, neg_mul, one_mul, Int.cast_neg,
    neg_eq_iff_eq_neg]

theorem sum_signedHistogram {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n : ℕ) :
    (∑ z : ZMod p, signedHistogram p c values n z) = n := by
  unfold signedHistogram
  rw [Histograms.sum_histogram]
  simp

theorem residue_zmod {p : ℕ} (hp : 0 < p) (c x : ℤ) :
    (residue p c x : ZMod p) = ((c * x : ℤ) : ZMod p) := by
  unfold residue
  rw [ZMod.natCast_toNat p (Int.emod_nonneg _ (by exact_mod_cast hp.ne')),
    ZMod.intCast_mod]

theorem residue_eq_iff {p : ℕ} [NeZero p] (c x : ℤ) {r : ℕ} (hr : r < p) :
    residue p c x = r ↔ ((c * x : ℤ) : ZMod p) = (r : ZMod p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  constructor
  · intro h
    rw [← residue_zmod hp, h]
  · intro h
    rw [← residue_zmod hp] at h
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (residue_lt hp c x),
      ZMod.val_natCast_of_lt hr] using hv

theorem signedHistogram_eq_count {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n r : ℕ) (hr : r < p) :
    signedHistogram p c values n (r : ZMod p) =
      count (fun i => residue p c (values i)) r n := by
  unfold signedHistogram Histograms.histogram count
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [residue_eq_iff c (values i) hr]

theorem signed_count_zero {p : ℕ} (hp : 0 < p)
    (c : ℤ) (values : ℕ → ℤ) (n r : ℕ) (hr : p ≤ r) :
    count (fun i => residue p c (values i)) r n = 0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi heq
  change residue p c (values i) = r at heq
  have h := residue_lt hp c (values i)
  omega

/-- This equality holds at every index, including the zero padding. -/
theorem padded_histogram_getD {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n cap r : ℕ) :
    (padTo cap (vector p (signedHistogram p c values n))).getD r 0 =
      (count (fun i => residue p c (values i)) r n : ℤ) := by
  rw [← asPolynomial_coeff, asPolynomial_padTo, asPolynomial_coeff]
  by_cases hr : r < p
  · rw [vector_getD _ _ _ hr, signedHistogram_eq_count c values n r hr]
  · rw [List.getD_eq_default _ _ (by rw [vector_length]; omega)]
    rw [signed_count_zero (Nat.pos_of_ne_zero (NeZero.ne p)) c values n r (by omega)]
    rfl

theorem padded_histogram_bound {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n cap : ℕ) :
    CoeffBound (padTo cap (vector p (signedHistogram p c values n))) (n : ℤ) := by
  intro r
  rw [padded_histogram_getD, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast count_le (fun i => residue p c (values i)) r n

theorem padded_histogram_segment {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) {n cap dst : ℕ} {μ : ℕ → ℤ}
    (hcap : p ≤ cap)
    (hout : ∀ r < cap, μ (dst + r) =
      (count (fun i => residue p c (values i)) r n : ℤ)) :
    Seg μ dst (padTo cap (vector p (signedHistogram p c values n))) := by
  intro r hr
  have hlen : (padTo cap (vector p (signedHistogram p c values n))).length = cap := by
    apply padTo_length
    rw [vector_length]
    exact hcap
  have hrcap : r < cap := by omega
  rw [← List.getD_eq_getElem _ 0 hr, padded_histogram_getD]
  exact hout r hrcap

/-- Arguments: source, histogram, item count, modulus, histogram capacity,
first scratch cell, remainder scratch cell, sign. -/
def body (pResidues pHistogram : ℕ) : Stmt :=
  (Stmt.seq (
  .call pResidues [v 0, v 5, v 2, v 3, v 6, v 7] 8 ) (
  .call pHistogram [v 5, v 1, v 2, v 4] 8
))

def time (n cap U : ℕ) : ℕ := residuesTime n U + histogramTime n cap + 30

theorem meets {pMain pResidues pEmod pHistogram pFill : ℕ}
    (hmain : P[pMain]? = some (body pResidues pHistogram))
    (hres : P[pResidues]? = some (residuesBody pEmod))
    (hem : P[pEmod]? = some emodBody)
    (hhist : P[pHistogram]? = some (histogramBody pFill))
    (hfill : P[pFill]? = some fillBody)
    {μ : ℕ → ℤ} {src dst n p cap codes work U : ℕ} {c : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hp : 0 < p) (hcap : p ≤ cap)
    (hsrc : src + n ≤ codes) (hdst : dst + cap ≤ codes)
    (hcodes : codes + n ≤ work)
    (hspace : work + (Nat.log 2 (U + 1) + 2) ≤ lim.space)
    (hc : |c| ≤ 1) (hword : (4 * U + 4 * p + 16 : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src + i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [src, dst, n, p, cap, codes, work, c] μ (time n cap U)
      fun _ μ' =>
        Seg μ' dst (padTo cap (vector p (signedHistogram p c (fun i => μ (src+i)) n))) ∧
          KeptBut μ μ' codes dst cap := by
  haveI : NeZero p := ⟨hp.ne'⟩
  apply Meets.of_body hmain
  unfold body time
  have hcall := residues_meets (d := d + 1) (src := src) (dst := codes)
    (n := n) (p := p) (work := work) (c := c) hres hem hw hd hp
    (by omega) hcodes hspace (by left; omega) hc hword hvalues
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residuesTime, histogramTime, countTime, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [residuesTime, histogramTime, countTime, residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, residuesTime, histogramTime, countTime, residueBudget] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hkeys, hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hcall₂ := histogram_meets (d := d + 1) (src := codes) (dst := dst)
    (n := n) (p := cap) (μ := μ₁) hhist hfill
    (fun i => residue p c (μ (src + i))) hw hd
    (by omega) (by omega) (by right; omega) hkeys
    (fun i hi => (residue_lt hp c (μ (src + i))).trans_le hcap)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall₂ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall₂ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residuesTime, histogramTime, countTime, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [residuesTime, histogramTime, countTime, residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, residuesTime, histogramTime, countTime, residueBudget] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hcounts, hkept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨padded_histogram_segment c (fun i => μ (src + i)) hcap hcounts, ?_⟩
  intro a ⟨ha, hout⟩
  exact (hkept₂ a hout).trans (hkept₁ a ⟨by omega, by omega⟩)

def program : Program :=
  [body 1 3, residuesBody 2, emodBody, histogramBody 4, fillBody]

theorem program_meets
    {μ : ℕ → ℤ} {src dst n p cap codes work U : ℕ} {c : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hp : 0 < p) (hcap : p ≤ cap)
    (hsrc : src + n ≤ codes) (hdst : dst + cap ≤ codes)
    (hcodes : codes + n ≤ work)
    (hspace : work + (Nat.log 2 (U + 1) + 2) ≤ lim.space)
    (hc : |c| ≤ 1) (hword : (4 * U + 4 * p + 16 : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src + i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [src, dst, n, p, cap, codes, work, c] μ (time n cap U)
      (fun _ μ' =>
        Seg μ' dst (padTo cap (vector p (signedHistogram p c (fun i => μ (src+i)) n))) ∧
          KeptBut μ μ' codes dst cap) := by
  exact meets rfl rfl rfl rfl rfl hw hd hp hcap hsrc hdst hcodes hspace hc hword hvalues

theorem time_bound (n cap U : ℕ) :
    time n cap U ≤ 13 * cap + 131 * n * (Nat.log 2 (U + 1) + 1) + 53 := by
  unfold time residuesTime residueBudget histogramTime countTime
  simp only [fillTime]
  nlinarith

end ThreeSum.LightResidueHistogram
end

section
/-! unit: Submission.ThreeSum.ModuloCounts (from Submission/Submission/ThreeSum/ModuloCounts.lean) -/

/-!
# Modular triple counts from the original integer arrays

This interface identifies the executable histogram/correlation lookup with
the exact `Arithmetic.modCount` used in the weighted false-triple argument.
The three indices retain their multiplicities even when input values repeat.
-/

namespace ThreeSum.ModuloCounts

open Finset LightResidueHistogram
open scoped BigOperators

def triples (nA nB nC : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  range nA ×ˢ (range nB ×ˢ range nC)

def difference (a b c : ℕ → ℤ) (t : ℕ × ℕ × ℕ) : ℤ :=
  c t.2.2 - b t.2.1 - a t.1

def count (p nA nB nC : ℕ) (a b c : ℕ → ℤ) : ℕ :=
  Arithmetic.modCount (triples nA nB nC) (difference a b c) (p : ℤ)

theorem cast_add_eq_iff_dvd (p : ℕ) (a b c : ℤ) :
    (a : ZMod p) + (b : ZMod p) = (c : ZMod p) ↔ (p : ℤ) ∣ c-b-a := by
  have h := ZMod.intCast_eq_intCast_iff_dvd_sub (a+b) c p
  rw [show c-(a+b) = c-b-a by ring] at h
  simpa only [Int.cast_add] using h

theorem count_eq_tripleMass {p : ℕ} [NeZero p]
    (nA nB nC : ℕ) (a b c : ℕ → ℤ) :
    count p nA nB nC a b c =
      Histograms.tripleMass (range nA) (range nB) (range nC)
        (fun i => (a i : ZMod p)) (fun i => (b i : ZMod p))
        (fun i => (c i : ZMod p)) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  unfold count Arithmetic.modCount triples difference Histograms.tripleMass
  simp only [sum_product, Arithmetic.dividesIndicator, one_mul]
  simp_rw [cast_add_eq_iff_dvd]

theorem count_eq_correlation {p : ℕ} [NeZero p]
    (nA nB nC : ℕ) (a b c : ℕ → ℤ) :
    count p nA nB nC a b c =
      ∑ i ∈ range nA, Balancing.correlation
        (signedHistogram p 1 c nC) (signedHistogram p 1 b nB) (a i : ZMod p) := by
  rw [count_eq_tripleMass, Histograms.tripleMass_eq_histogram]
  unfold LightResidueHistogram.signedHistogram
  simp only [one_mul]

theorem count_le (p nA nB nC : ℕ) (a b c : ℕ → ℤ) :
    count p nA nB nC a b c ≤ nA*nB*nC := by
  have h : count p nA nB nC a b c ≤ (triples nA nB nC).card := by
    unfold count Arithmetic.modCount
    calc
      _ ≤ ∑ _t ∈ triples nA nB nC, (1 : ℕ) := by
        apply sum_le_sum
        intro t ht
        unfold Arithmetic.dividesIndicator
        split <;> omega
      _ = _ := by simp
  simpa only [triples, card_product, card_range, Nat.mul_assoc] using h

theorem signedHistogram_congr {p c n} {a b : ℕ → ℤ}
    (hab : ∀ i < n, a i = b i) :
    signedHistogram p c a n = signedHistogram p c b n := by
  funext z
  unfold signedHistogram Histograms.histogram
  apply sum_congr rfl
  intro i hi
  simp only [hab i (mem_range.mp hi)]

theorem correlation_le {p : ℕ} [NeZero p]
    (nB nC : ℕ) (b c : ℕ → ℤ) (z : ZMod p) :
    Balancing.correlation (signedHistogram p 1 c nC) (signedHistogram p 1 b nB) z
      ≤ nB*nC := by
  have h := single_le_sum (f := Balancing.correlation
    (signedHistogram p 1 c nC) (signedHistogram p 1 b nB))
    (fun _ _ => Nat.zero_le _) (mem_univ z)
  rw [Balancing.sum_correlation, sum_signedHistogram, sum_signedHistogram] at h
  simpa only [Nat.mul_comm nC nB] using h

end ThreeSum.ModuloCounts
end

section
/-! unit: Submission.ThreeSum.LightLookupSum (from Submission/Submission/ThreeSum/LightLookupSum.lean) -/

/-!
# Summing an array of indirect nonnegative table lookups

The program reads each key once and adds its table entry to a word-sized
accumulator. The contract counts the loop, address arithmetic, both loads,
and additions. It does not change memory.
-/

namespace ThreeSum.LightLookupSum

open Light Finset
open scoped BigOperators

def prefixSum (f : ℕ → ℕ) (key : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f (key i)

theorem prefixSum_zero (f key : ℕ → ℕ) : prefixSum f key 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ (f key : ℕ → ℕ) (j : ℕ) :
    prefixSum f key (j+1) = prefixSum f key j + f (key j) := by
  exact sum_range_succ _ _

theorem prefixSum_le (f key : ℕ → ℕ) {n B j : ℕ}
    (hvalue : ∀ i < n, f (key i) ≤ B) (hj : j ≤ n) :
    prefixSum f key j ≤ j*B := by
  unfold prefixSum
  calc
    _ ≤ ∑ _i ∈ range j, B := sum_le_sum fun i hi => hvalue i (by
      have := mem_range.mp hi
      omega)
    _ = _ := by simp

def loopBody : Stmt :=
  .set 4 ((Expr.op Op.add (v 4 ) ( M ((Expr.op Op.add (v 1 ) ( M ((Expr.op Op.add (v 0 ) ( v 5)))))))))

/-- Arguments: key array, value table, number of keys, table length. -/
def body : Stmt :=
  (Stmt.seq (
  .set 4 (k 0) ) (Stmt.seq (
  .for 5 (v 2) loopBody ) (
  .set 0 (v 4)
)))

def time (n : ℕ) : ℕ := 24*n+20

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pThis : ℕ} (hThis : P[pThis]? = some body)
    {μ : ℕ → ℤ} {keys table n p B : ℕ} (key f : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hkeys : keys+n ≤ lim.space) (htable : table+p ≤ lim.space)
    (hkey : ∀ i < n, μ (keys+i) = (key i : ℤ))
    (hrange : ∀ i < n, key i < p)
    (hread : ∀ r < p, μ (table+r) = (f r : ℤ))
    (hvalue : ∀ r < p, f r ≤ B)
    (hword : (n*B : ℕ) ≤ lim.word) :
    Meets lim P pThis d [keys, table, n, p] μ (time n)
      fun r μ' => r = (prefixSum f key n : ℤ) ∧ μ' = μ := by
  have hv : ∀ i < n, f (key i) ≤ B := fun i hi => hvalue (key i) (hrange i hi)
  apply Meets.of_body hThis
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 24*n+6)
    (Q := fun σ => σ = ⟨frame [(keys : ℤ), table, n, p, prefixSum f key n, n], μ⟩)
    (fun j σ => σ = ⟨frame [(keys : ℤ), table, n, p, prefixSum f key j, j], μ⟩)
    n 16 ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · simp [prefixSum_zero, update_frame_setLocal]
  · rintro j _ hj _ rfl
    have hkr := hrange j hj
    have hkeyread := hkey j hj
    have htread := hread (key j) hkr
    have hsum := prefixSum_le f key hv (j := j+1) (by omega)
    have hsumword : (prefixSum f key (j+1) : ℤ) ≤ lim.word := by
      have hmul : (j+1)*B ≤ n*B := Nat.mul_le_mul_right B (by omega)
      exact (by exact_mod_cast hsum.trans hmul :
        (prefixSum f key (j+1) : ℤ) ≤ (n*B : ℕ)).trans hword
    have hsumcast : (prefixSum f key j : ℤ) + f (key j) = prefixSum f key (j+1) := by
      rw [prefixSum_succ, Nat.cast_add]
    unfold loopBody
    refine Ends.setLast ?_ (hs := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hkeyread, htread, hsumcast] <;> omega))
      (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [hkeyread, htread, hsumcast, update_frame_setLocal]
  · intro σ hcounter hshape
    exact hshape
  · rintro j _ hj _ rfl
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · intro σ hshape
    rw [hshape]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (prefixSum f key n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

def program : Program := [body]

theorem program_meets
    {μ : ℕ → ℤ} {keys table n p B : ℕ} (key f : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hkeys : keys+n ≤ lim.space) (htable : table+p ≤ lim.space)
    (hkey : ∀ i < n, μ (keys+i) = (key i : ℤ))
    (hrange : ∀ i < n, key i < p)
    (hread : ∀ r < p, μ (table+r) = (f r : ℤ))
    (hvalue : ∀ r < p, f r ≤ B)
    (hword : (n*B : ℕ) ≤ lim.word) :
    Meets lim program 0 d [keys, table, n, p] μ (time n)
      (fun r μ' => r = (prefixSum f key n : ℤ) ∧ μ' = μ) :=
  meets rfl key f hw hkeys htable hkey hrange hread hvalue hword

end ThreeSum.LightLookupSum
end

section
/-! unit: Submission.ThreeSumApsp.Lang.Lib.Logs (from Submission/Submission/ThreeSumApsp/Lang/Lib/Logs.lean) -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Logarithms, the cube root and halves, without division

Four routines on local variables only; none of them touches the memory.

* log2(x) returns ⌊log₂ x⌋ (0 for x = 0) by doubling (`log2_meets`).
* clog2(x) returns ⌈log₂ x⌉ (0 for x ≤ 1) by doubling (`clog2_meets`).
* cbrtCeil(n) returns the least s with s³ ≥ n, which is ⌈n^{1/3}⌉, by counting up
  (`cbrtCeil_meets`).
* half(h) returns ⌈h/2⌉ by counting up (`half_meets`).

Each of them is one loop that tries the candidates 0, 1, 2, … in turn.  Local variable 0 holds the
argument and receives the result, local variable 1 holds the candidate (`Arg`, `Cand`), and the two
logarithms keep a power of two in local variable 2 (`Power`).
-/


namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Logs

/-- The local variables of the routines: the argument, which the result replaces, the candidate,
and a power of two. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Cand : ℕ := 1
@[inherit_doc Arg] abbrev Power : ℕ := 2

end Logs

open Logs

/-! ## The logarithm, rounded down -/

/-- log2(x): the candidate is L, and the power is 2^(L + 1). -/
def log2Body : Stmt :=
  (Stmt.seq (
  .set Cand (k 0) ) (Stmt.seq (
  .set Power (k 2) ) (Stmt.seq (
  .while ((Cond.le (v Power ) ( v Arg))) (
    (Stmt.seq (
    .set Power ((Expr.op Op.add (v Power ) ( v Power))) ) (
    .set Cand ((Expr.op Op.add (v Cand ) ( k 1)))))) ) (
  .set Arg (v Cand)
))))

/-- The time of log2. -/
@[simp] def log2Time (x : ℕ) : ℕ := 14 * Nat.log 2 x + 12

/-- **log2(x)** returns ⌊log₂ x⌋ and leaves the memory as it is. -/
theorem log2_meets {p x : ℕ} (hp : P[p]? = some log2Body) (μ : ℕ → ℤ)
    (hword : ((2 * x + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [x] μ (log2Time x) fun r μ' => r = (Nat.log 2 x : ℤ) ∧ μ' = μ := by
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  refine .of_body hp ?_
  unfold log2Body log2Time
  -- L := 0; p := 2
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 2 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  -- while p ≤ x.  Before round i, L = i and p = 2^(i + 1).
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [x, i, (2 ^ (i + 1) : ℕ)], μ⟩)
    (Nat.log 2 x) (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hi
    have hle : 2 ^ (i + 1) ≤ x :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hx)
    have hix : i < x := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num))
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hle)
    rw [show 2 ^ (i + 1 + 1) = 2 ^ (i + 1) + 2 ^ (i + 1) by ring]
    generalize 2 ^ (i + 1) = q at hle
    -- The test is safe and holds.  p := p + p; L := L + 1 is safe and leads to the next state.
    exact ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 2 ^ (Nat.log 2 x + 1) = q at hlt
    refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), ?_⟩
    -- the result is L
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (Nat.log 2 x) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

/-! ## The logarithm, rounded up -/

/-- clog2(x): the candidate is L, and the power is 2^L. -/
def clog2Body : Stmt :=
  (Stmt.seq (
  .set Cand (k 0) ) (Stmt.seq (
  .set Power (k 1) ) (Stmt.seq (
  .while ((Cond.lt (v Power ) ( v Arg))) (
    (Stmt.seq (
    .set Power ((Expr.op Op.add (v Power ) ( v Power))) ) (
    .set Cand ((Expr.op Op.add (v Cand ) ( k 1)))))) ) (
  .set Arg (v Cand)
))))

/-- The time of clog2. -/
@[simp] def clog2Time (x : ℕ) : ℕ := 12 * Nat.clog 2 x + 10

/-- **clog2(x)** returns ⌈log₂ x⌉ and leaves the memory as it is. -/
theorem clog2_meets {p x : ℕ} (hp : P[p]? = some clog2Body) (μ : ℕ → ℤ)
    (hword : ((2 * x + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [x] μ (clog2Time x) fun r μ' => r = (Nat.clog 2 x : ℤ) ∧ μ' = μ := by
  have hle : x ≤ 2 ^ Nat.clog 2 x := Nat.le_pow_clog (by norm_num) x
  refine .of_body hp ?_
  unfold clog2Body clog2Time
  -- L := 0; p := 1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  -- while p < x.  Before round i, L = i and p = 2^i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [x, i, (2 ^ i : ℕ)], μ⟩)
    (Nat.clog 2 x) (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt : 2 ^ i < x := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hix : i < x := lt_trans (Nat.lt_pow_self (by norm_num)) hlt
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring]
    generalize 2 ^ i = q at hlt
    -- The test is safe and holds.  p := p + p; L := L + 1 is safe and leads to the next state.
    exact ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 2 ^ Nat.clog 2 x = q at hle
    refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), ?_⟩
    -- the result is L
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (Nat.clog 2 x) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

/-! ## The cube root, rounded up -/

/-- Some cube is at least n. -/
theorem exists_le_cube (n : ℕ) : ∃ s, n ≤ s ^ 3 := ⟨n, Nat.le_self_pow (by norm_num) n⟩

/-- The least s with s³ ≥ n. -/
def cbrtLeast (n : ℕ) : ℕ := Nat.find (exists_le_cube n)

theorem le_cbrtLeast_pow (n : ℕ) : n ≤ cbrtLeast n ^ 3 := Nat.find_spec (exists_le_cube n)

theorem pow_lt_of_lt_cbrtLeast {n s : ℕ} (h : s < cbrtLeast n) : s ^ 3 < n :=
  not_le.1 (Nat.find_min (exists_le_cube n) h)

theorem cbrtLeast_le {n s : ℕ} (h : n ≤ s ^ 3) : cbrtLeast n ≤ s :=
  Nat.find_min' (exists_le_cube n) h

theorem cbrtLeast_le_self (n : ℕ) : cbrtLeast n ≤ n :=
  cbrtLeast_le (Nat.le_self_pow (by norm_num) n)

/-- The number ⌈n^{1/3}⌉ is at least 1 for n ≥ 1. -/
theorem one_le_cbrtLeast {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cbrtLeast n := by
  by_contra h
  have hpow := le_cbrtLeast_pow n
  rw [show cbrtLeast n = 0 by omega] at hpow
  omega

/-- The cube of the rounded cube root is at most 8 n. -/
theorem cbrtLeast_pow_le (n : ℕ) : cbrtLeast n ^ 3 ≤ 8 * n := by
  rcases Nat.eq_zero_or_pos (cbrtLeast n) with h | h
  · simp [h]
  obtain ⟨s, hs⟩ : ∃ s, cbrtLeast n = s + 1 := ⟨cbrtLeast n - 1, by omega⟩
  have h1 : s ^ 3 < n := pow_lt_of_lt_cbrtLeast (by omega)
  rw [hs]
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    omega
  · calc (s + 1) ^ 3 ≤ (2 * s) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * s ^ 3 := by ring
      _ ≤ 8 * n := by omega

/-- The squares and cubes of the candidates fit in a word. -/
private theorem abs_cube_le {n i : ℕ} (hword : ((8 * n + 1 : ℕ) : ℤ) ≤ lim.word)
    (hi : i ≤ cbrtLeast n) : |(i : ℤ) * i| ≤ lim.word ∧ |(i : ℤ) * i * i| ≤ lim.word := by
  have hcube : i * i * i ≤ 8 * n :=
    calc i * i * i = i ^ 3 := by ring
      _ ≤ cbrtLeast n ^ 3 := Nat.pow_le_pow_left hi 3
      _ ≤ 8 * n := cbrtLeast_pow_le n
  have hsquare : i * i ≤ i * i * i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · exact Nat.le_mul_of_pos_right _ h
  have hcube' : (i : ℤ) * i * i ≤ 8 * n := by exact_mod_cast hcube
  have hsquare' : (i : ℤ) * i ≤ 8 * n := by exact_mod_cast hsquare.trans hcube
  have h2 : (0 : ℤ) ≤ (i : ℤ) * i := by positivity
  have h3 : (0 : ℤ) ≤ (i : ℤ) * i * i := by positivity
  push_cast at hword
  exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- cbrtCeil(n): the candidate is s. -/
def cbrtCeilBody : Stmt :=
  (Stmt.seq (
  .set Cand (k 0) ) (Stmt.seq (
  .while ((Cond.lt ((Expr.op Op.mul (Expr.op Op.mul (v Cand ) ( v Cand )) ( v Cand)) ) ( v Arg))) (
    .set Cand ((Expr.op Op.add (v Cand ) ( k 1)))) ) (
  .set Arg (v Cand)
)))

/-- The time of cbrtCeil. -/
@[simp] def cbrtCeilTime (n : ℕ) : ℕ := 12 * cbrtLeast n + 12

/-- **cbrtCeil(n)** returns the least s with s³ ≥ n and leaves the memory as it is. -/
theorem cbrtCeil_meets {p n : ℕ} (hp : P[p]? = some cbrtCeilBody) (μ : ℕ → ℤ)
    (hword : ((8 * n + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [n] μ (cbrtCeilTime n) fun r μ' => r = (cbrtLeast n : ℤ) ∧ μ' = μ := by
  have hsn : cbrtLeast n ≤ n := cbrtLeast_le_self n
  refine .of_body hp ?_
  unfold cbrtCeilBody cbrtCeilTime
  -- s := 0
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  -- while s³ < n.  Before round i, s = i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [n, i], μ⟩) (cbrtLeast n) (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt : (i : ℤ) * i * i < n := by
      have := pow_lt_of_lt_cbrtLeast hi
      rw [show i ^ 3 = i * i * i by ring] at this
      exact_mod_cast this
    -- The test is safe and holds.  s := s + 1 is safe and leads to the next state.
    exact ⟨by simpa using abs_cube_le hword hi.le, by simpa using hlt, by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),
      by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hle : (n : ℤ) ≤ (cbrtLeast n : ℤ) * cbrtLeast n * cbrtLeast n := by
      have := le_cbrtLeast_pow n
      rw [show cbrtLeast n ^ 3 = cbrtLeast n * cbrtLeast n * cbrtLeast n by ring] at this
      exact_mod_cast this
    refine ⟨by simpa using abs_cube_le hword le_rfl, by simpa using hle, ?_⟩
    -- the result is s
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (cbrtLeast n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

/-! ## Halves, rounded up -/

/-- half(h): the candidate is r. -/
def halfBody : Stmt :=
  (Stmt.seq (
  .set Cand (k 0) ) (Stmt.seq (
  .while ((Cond.lt ((Expr.op Op.add (v Cand ) ( v Cand)) ) ( v Arg))) (
    .set Cand ((Expr.op Op.add (v Cand ) ( k 1)))) ) (
  .set Arg (v Cand)
)))

/-- The time of half. -/
@[simp] def halfTime (h : ℕ) : ℕ := 10 * ((h + 1) / 2) + 10

/-- **half(h)** returns ⌈h/2⌉ and leaves the memory as it is. -/
theorem half_meets {p h : ℕ} (hp : P[p]? = some halfBody) (μ : ℕ → ℤ)
    (hword : ((h + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [h] μ (halfTime h) fun r μ' => r = (((h + 1) / 2 : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold halfBody halfTime
  -- r := 0
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  -- while r + r < h.  Before round i, r = i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [h, i], μ⟩) ((h + 1) / 2) (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    -- The test is safe and holds.  r := r + 1 is safe and leads to the next state.
    exact ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), ?_⟩
    -- the result is r
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((h + 1) / 2 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

end Light
end

section
/-! unit: Submission.ThreeSum.LightKaratsuba (from Submission/Submission/ThreeSum/LightKaratsuba.lean) -/

/-!
# Karatsuba as a fixed program in the benchmark language

The procedure below is a finite `Light.Stmt`, independent of the input
capacity. Recursive products share an eight-capacity scratch area. The
linear-time `half` routine avoids an additional persistent power table.
-/

namespace ThreeSum.LightKaratsuba

open Light
open ThreeSum.Karatsuba
open Polynomial

abbrev Len : ℕ := 0
abbrev Left : ℕ := 1
abbrev Right : ℕ := 2
abbrev Out : ℕ := 3
abbrev Work : ℕ := 4
abbrev Half : ℕ := 5
abbrev Unused : ℕ := 6

def joinBody (pLinear pFill : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLinear [(Expr.op Op.add (v Work ) ( (Expr.op Op.mul (k 2 ) ( v Len)))), v Work, (Expr.op Op.add ( v Work ) ( (Expr.op Op.mul (k 2 ) ( v Len)))),
    v Len, (Expr.op Op.sub ( k 0 ) ( k 1))] Unused ) (Stmt.seq (
  .call pLinear [(Expr.op Op.add (v Work ) ( (Expr.op Op.mul (k 2 ) ( v Len)))), (Expr.op Op.add ( v Work ) ( v Len)),
    (Expr.op Op.add (
    v Work ) ( (Expr.op Op.mul (k 2 ) ( v Len)))), v Len, (Expr.op Op.sub ( k 0 ) ( k 1))] Unused ) (Stmt.seq (
  .call pFill [v Out, (Expr.op Op.mul ( k 2 ) ( v Len)), k 0] Unused ) (Stmt.seq (
  .call pLinear [v Out, v Work, v Out, v Len, k 1] Unused ) (Stmt.seq (
  .call pLinear [(Expr.op Op.add (v Out ) ( v Half)), (Expr.op Op.add ( v Work ) ( (Expr.op Op.mul (k 2 ) ( v Len)))),
    (Expr.op Op.add (
    v Out ) ( v Half)), v Len, k 1] Unused ) (
  .call pLinear [(Expr.op Op.add (v Out ) ( v Len)), (Expr.op Op.add ( v Work ) ( v Len)),
    (Expr.op Op.add (
    v Out ) ( v Len)), v Len, k 1] Unused
))))))

def recurseBody (pSelf pHalf pLinear pFill : ℕ) : Stmt :=
  (Stmt.seq (
  .call pHalf [v Len] Half ) (Stmt.seq (
  .call pLinear [v Left, (Expr.op Op.add ( v Left ) ( v Half)), (Expr.op Op.add ( v Work ) ( (Expr.op Op.mul (k 3 ) ( v Len)))),
    v Half, k 1] Unused ) (Stmt.seq (
  .call pLinear [v Right, (Expr.op Op.add ( v Right ) ( v Half)),
    (Expr.op Op.add (Expr.op Op.add (
    v Work ) ( (Expr.op Op.mul (k 3 ) ( v Len)) )) ( v Half)), v Half, k 1] Unused ) (Stmt.seq (
  .call pSelf [v Half, v Left, v Right, v Work,
    (Expr.op Op.add (
    v Work ) ( (Expr.op Op.mul (k 4 ) ( v Len))))] Unused ) (Stmt.seq (
  .call pSelf [v Half, (Expr.op Op.add ( v Left ) ( v Half)), (Expr.op Op.add ( v Right ) ( v Half)),
    (Expr.op Op.add (
    v Work ) ( v Len)), (Expr.op Op.add ( v Work ) ( (Expr.op Op.mul (k 4 ) ( v Len))))] Unused ) (Stmt.seq (
  .call pSelf [v Half, (Expr.op Op.add ( v Work ) ( (Expr.op Op.mul (k 3 ) ( v Len)))),
    (Expr.op Op.add (Expr.op Op.add (
    v Work ) ( (Expr.op Op.mul (k 3 ) ( v Len)) )) ( v Half)), (Expr.op Op.add ( v Work ) ( (Expr.op Op.mul (k 2 ) ( v Len)))),
    (Expr.op Op.add (
    v Work ) ( (Expr.op Op.mul (k 4 ) ( v Len))))] Unused ) (
  joinBody pLinear pFill
)))))))

def baseBody : Stmt :=
  (Stmt.seq (
  .store (v Out) ((Expr.op Op.mul (M (v Left) ) ( M (v Right)))) ) (
  .store ((Expr.op Op.add (v Out ) ( k 1))) (k 0)
))

def body (pSelf pHalf pLinear pFill : ℕ) : Stmt :=
  .ite ((Cond.lt (k 1 ) ( v Len))) (recurseBody pSelf pHalf pLinear pFill) baseBody

structure Procs (P : Program) (pSelf pHalf pLinear pFill : ℕ) : Prop where
  self : P[pSelf]? = some (body pSelf pHalf pLinear pFill)
  half : P[pHalf]? = some halfBody
  linear : P[pLinear]? = some LightArray.linearBody
  fill : P[pFill]? = some fillBody

/-- The conservative recurrence has ample space for all expression and call
costs; a proof of a procedure must discharge this bound through `Ends`. -/
def time : ℕ → ℕ
  | 0 => 30
  | k + 1 => 3 * time k + 2500 * 2 ^ k

theorem time_bound (k : ℕ) : time k + 2500 * 2 ^ k ≤ 2530 * 3 ^ k := by
  induction k with
  | zero => norm_num [time]
  | succ k ih =>
    simp only [time, pow_succ]
    nlinarith

theorem time_le (k : ℕ) : time k ≤ 2530 * 3 ^ k :=
  (Nat.le_add_right _ _).trans (time_bound k)

theorem time_fifth_power (k : ℕ) :
    time k ^ 5 ≤ 2530 ^ 5 * (2 ^ k) ^ 8 := by
  have ht := Nat.pow_le_pow_left (time_le k) 5
  have hp : (3 : ℕ) ^ 5 ≤ 2 ^ 8 := by norm_num
  have hp' := Nat.pow_le_pow_left hp k
  calc
    _ ≤ (2530 * 3 ^ k) ^ 5 := ht
    _ = 2530 ^ 5 * (3 ^ 5) ^ k := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 5, pow_mul]
    _ ≤ 2530 ^ 5 * (2 ^ 8) ^ k := Nat.mul_le_mul_left _ hp'
    _ = _ := by rw [← pow_mul, Nat.mul_comm 8 k, pow_mul]

def ProductAt (μ : ℕ → ℤ) (out n : ℕ) (as bs : List ℤ) : Prop :=
  ∀ j < 2 * n, μ (out + j) = (asPolynomial as * asPolynomial bs).coeff j

/-- Only the output cells below the scratch pointer may change. -/
def Result (μ : ℕ → ℤ) (out n work : ℕ) (as bs : List ℤ) (μ' : ℕ → ℤ) : Prop :=
  ProductAt μ' out n as bs ∧ KeptBut μ μ' work out (2 * n)

def wordBound (n U : ℕ) : ℕ := 128 * n ^ 3 * (U + 1) ^ 2

def window (f : ℕ → ℤ) (offset n j : ℕ) : ℤ :=
  if offset ≤ j ∧ j < offset + n then f (j - offset) else 0

theorem window_bound {f : ℕ → ℤ} {offset n j U : ℕ}
    (hf : ∀ i < n, |f i| ≤ U) : |window f offset n j| ≤ U := by
  unfold window
  split_ifs with hj
  · exact hf _ (by omega)
  · simpa using (Nat.cast_nonneg U : (0 : ℤ) ≤ U)

theorem linear_update_full {μ μ' : ℕ → ℤ} {out src offset n N : ℕ}
    {c : ℤ} {f g : ℕ → ℤ} (hfit : offset + n ≤ N)
    (hOld : ∀ j < N, μ (out + j) = f j)
    (hSrc : ∀ i < n, μ (src + i) = g i)
    (hWrite : ∀ i < n,
      μ' (out + offset + i) = μ (out + offset + i) + c * μ (src + i))
    (hkeep : SameOutside μ μ' (out + offset) n) :
    ∀ j < N, μ' (out + j) = f j + window (fun i => c * g i) offset n j := by
  intro j hj
  unfold window
  split_ifs with hin
  · have hi : j - offset < n := by omega
    have he : out + offset + (j - offset) = out + j := by omega
    have hr := hWrite (j - offset) hi
    rw [he, hOld j hj, hSrc _ hi] at hr
    exact hr
  · have hr := hkeep (out + j) (by omega)
    simpa only [add_zero, hOld j hj] using hr

def joined (μ : ℕ → ℤ) (work n half j : ℕ) : ℤ :=
  window (fun i => μ (work + i)) 0 n j +
  window (fun i => μ (work + 2 * n + i) - μ (work + i) - μ (work + n + i)) half n j +
  window (fun i => μ (work + n + i)) n n j

def joinTime (n : ℕ) : ℕ := 200 * n + 300

section Join

variable {lim : Limits} {P : Program} {d pLinear pFill : ℕ}

theorem join_ends (hLinear : P[pLinear]? = some LightArray.linearBody)
    (hFill : P[pFill]? = some fillBody)
    {μ : ℕ → ℤ} {n half a b out work U : ℕ} {r : ℤ}
    (hn : 0 < n) (hhalf : 2 * half = n)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hout : out + 2 * n ≤ work) (hwork : work + 3 * n ≤ lim.space)
    (hword : 10 * (U : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (work + i)| ≤ U ∧ |μ (work + n + i)| ≤ U ∧
      |μ (work + 2 * n + i)| ≤ U)
    (hd : d < lim.depth) :
    Ends lim P d (joinBody pLinear pFill)
      ⟨frame [n, a, b, out, work, half, r], μ⟩ (joinTime n) fun σ' =>
      (∀ j < 2 * n, σ'.mem (out + j) = joined μ work n half j) ∧
        KeptBut μ σ'.mem work out (2 * n) := by
  unfold joinBody
  have hU : (0 : ℤ) ≤ U := Nat.cast_nonneg U
  have hcall1 := LightArray.linear_bounded_meets (d := d + 1) hLinear
    (μ := μ) (srcA := work + 2 * n) (srcB := work) (dst := work + 2 * n)
    (n := n) (U := U) (c := -1) hw (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr (by omega)) (by norm_num) (by omega)
    (fun i hi => ⟨(hvalues i hi).2.2, (hvalues i hi).1⟩)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall1 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall1 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, joinTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [joinTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, joinTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hr₁, hk₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hz01 : ∀ i < n, μ₁ (work + i) = μ (work + i) :=
    fun i hi => hk₁ _ (by omega)
  have hz21 : ∀ i < n, μ₁ (work + n + i) = μ (work + n + i) :=
    fun i hi => hk₁ _ (by omega)
  have hm1 : ∀ i < n, |μ₁ (work + 2 * n + i)| ≤ 2 * (U : ℤ) := by
    intro i hi
    rw [hr₁ i hi]
    have hab := abs_sub (μ (work + 2 * n + i)) (μ (work + i))
    have hv := hvalues i hi
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      hab.trans (by omega : |μ (work + 2 * n + i)| + |μ (work + i)| ≤ 2 * (U : ℤ))
  have hcall2 := LightArray.linear_bounded_meets (d := d + 1) hLinear
    (μ := μ₁) (srcA := work + 2 * n) (srcB := work + n) (dst := work + 2 * n)
    (n := n) (U := 2 * U) (c := -1) hw (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr (by omega)) (by norm_num) (by push_cast; omega)
    (fun i hi => ⟨by simpa using hm1 i hi, by rw [hz21 i hi]; have := (hvalues i hi).2.1; push_cast; omega⟩)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall2 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall2 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, joinTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [joinTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, joinTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hr₂, hk₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hz02 : ∀ i < n, μ₂ (work + i) = μ (work + i) :=
    fun i hi => (hk₂ _ (by omega)).trans (hz01 i hi)
  have hz22 : ∀ i < n, μ₂ (work + n + i) = μ (work + n + i) :=
    fun i hi => (hk₂ _ (by omega)).trans (hz21 i hi)
  have hmiddle : ∀ i < n, μ₂ (work + 2 * n + i) =
      μ (work + 2 * n + i) - μ (work + i) - μ (work + n + i) := by
    intro i hi
    rw [hr₂ i hi, hr₁ i hi, hz21 i hi]
    ring
  have hm2 : ∀ i < n, |μ₂ (work + 2 * n + i)| ≤ 3 * (U : ℤ) := by
    intro i hi
    rw [hmiddle i hi]
    have h₁ := abs_sub (μ (work + 2 * n + i)) (μ (work + i))
    have h₂ := abs_sub (μ (work + 2 * n + i) - μ (work + i)) (μ (work + n + i))
    have hv := hvalues i hi
    omega
  have hfill := fill_meets (d := d + 1) hFill (μ := μ₂) (dst := out) (n := 2 * n)
    (x := 0) hw (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hfill _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hfill ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, joinTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [joinTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, joinTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₃ ⟨hzeroSeg, hk₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have hzero : ∀ j < 2 * n, μ₃ (out + j) = 0 := by
    intro j hj
    rw [hzeroSeg j (by simpa using hj)]
    exact List.getElem_replicate ..
  have hz03 : ∀ i < n, μ₃ (work + i) = μ (work + i) :=
    fun i hi => (hk₃ _ (by omega)).trans (hz02 i hi)
  have hz23 : ∀ i < n, μ₃ (work + n + i) = μ (work + n + i) :=
    fun i hi => (hk₃ _ (by omega)).trans (hz22 i hi)
  have hm3 : ∀ i < n, μ₃ (work + 2 * n + i) = μ₂ (work + 2 * n + i) :=
    fun i hi => hk₃ _ (by omega)
  have hcall3 := LightArray.linear_bounded_meets (d := d + 1) hLinear
    (μ := μ₃) (srcA := out) (srcB := work) (dst := out)
    (n := n) (U := U) (c := 1) hw (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr (by omega)) (by norm_num) (by omega)
    (fun i hi => ⟨by rw [hzero i (by omega), abs_zero]; exact hU,
      by rw [hz03 i hi]; exact (hvalues i hi).1⟩)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall3 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall3 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, joinTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [joinTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, joinTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₄ ⟨hr₄, hk₄⟩; try with_unfolding_none refine Ends.skip ?_))
  have hfirst : ∀ j < 2 * n, μ₄ (out + j) = window (fun i => μ (work + i)) 0 n j := by
    have ht := linear_update_full (offset := 0) (by omega : 0 + n ≤ 2 * n)
      hzero hz03 (by simpa only [Nat.add_zero] using hr₄)
      (by simpa only [Nat.add_zero] using hk₄)
    simpa only [one_mul, zero_add] using ht
  have hz24 : ∀ i < n, μ₄ (work + n + i) = μ (work + n + i) :=
    fun i hi => (hk₄ _ (by omega)).trans (hz23 i hi)
  have hm4 : ∀ i < n, μ₄ (work + 2 * n + i) = μ₂ (work + 2 * n + i) :=
    fun i hi => (hk₄ _ (by omega)).trans (hm3 i hi)
  have hcall4 := LightArray.linear_bounded_meets (d := d + 1) hLinear
    (μ := μ₄) (srcA := out + half) (srcB := work + 2 * n) (dst := out + half)
    (n := n) (U := 3 * U) (c := 1) hw (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr (by omega)) (by norm_num) (by push_cast; omega)
    (fun i hi => ⟨by
      rw [show out + half + i = out + (half + i) by omega, hfirst _ (by omega)]
      have ht := window_bound (offset := 0) (j := half + i) (fun j hj => (hvalues j hj).1)
      push_cast; omega,
      by rw [hm4 i hi]; simpa using hm2 i hi⟩)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall4 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall4 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, joinTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [joinTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, joinTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₅ ⟨hr₅, hk₅⟩; try with_unfolding_none refine Ends.skip ?_))
  have hm4' : ∀ i < n, μ₄ (work + 2 * n + i) =
      μ (work + 2 * n + i) - μ (work + i) - μ (work + n + i) :=
    fun i hi => (hm4 i hi).trans (hmiddle i hi)
  have hsecond : ∀ j < 2 * n, μ₅ (out + j) =
      window (fun i => μ (work + i)) 0 n j +
      window (fun i => μ (work + 2 * n + i) - μ (work + i) - μ (work + n + i)) half n j := by
    have ht := linear_update_full (by omega : half + n ≤ 2 * n) hfirst hm4' hr₅ hk₅
    simpa only [one_mul] using ht
  have hz25 : ∀ i < n, μ₅ (work + n + i) = μ (work + n + i) :=
    fun i hi => (hk₅ _ (by omega)).trans (hz24 i hi)
  have hcall5 := LightArray.linear_bounded_meets (d := d + 1) hLinear
    (μ := μ₅) (srcA := out + n) (srcB := work + n) (dst := out + n)
    (n := n) (U := 4 * U) (c := 1) hw (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr (by omega)) (by norm_num) (by push_cast; omega)
    (fun i hi => ⟨by
      rw [show out + n + i = out + (n + i) by omega, hsecond _ (by omega)]
      have h₁ := window_bound (offset := 0) (j := n + i) (fun j hj => (hvalues j hj).1)
      have h₂ : |window (fun j => μ (work + 2 * n + j) - μ (work + j) -
          μ (work + n + j)) half n (n + i)| ≤ 3 * (U : ℤ) := by
        have hv := window_bound (offset := half) (j := n + i) (U := 3 * U)
          (f := fun j => μ (work + 2 * n + j) - μ (work + j) - μ (work + n + j))
          (fun j hj => by rw [← hmiddle j hj]; simpa using hm2 j hj)
        simpa using hv
      have hs := abs_add_le
        (window (fun j => μ (work + j)) 0 n (n + i))
        (window (fun j => μ (work + 2 * n + j) - μ (work + j) - μ (work + n + j)) half n (n + i))
      push_cast; omega,
      by rw [hz25 i hi]; have := (hvalues i hi).2.1; push_cast; omega⟩)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall5 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall5 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, joinTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [joinTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, joinTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₆ ⟨hr₆, hk₆⟩; try with_unfolding_none refine Ends.skip ?_))
  constructor
  · have ht := linear_update_full (by omega : n + n ≤ 2 * n) hsecond hz25 hr₆ hk₆
    simpa only [one_mul, joined] using ht
  · intro j hj
    change μ₆ j = μ j
    rw [hk₆ j (by omega), hk₅ j (by omega), hk₄ j (by omega), hk₃ j hj.2,
      hk₂ j (by omega), hk₁ j (by omega)]

end Join

section BaseCase

variable {lim : Limits} {P : Program} {d : ℕ}

theorem base_ends {μ : ℕ → ℤ} {a b out work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a + 1 ≤ lim.space) (hb : b + 1 ≤ lim.space)
    (hout : out + 2 ≤ lim.space) (hmul : |μ a * μ b| ≤ lim.word) :
    Ends lim P d baseBody ⟨frame [1, a, b, out, work], μ⟩ 12 fun σ' =>
      σ'.mem out = μ a * μ b ∧ σ'.mem (out + 1) = 0 ∧
        SameOutside μ σ'.mem out 2 := by
  unfold baseBody
  have hm := abs_le.mp hmul
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen out (μ a * μ b) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out + 1) 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · intro j hj
    simp only [Function.update_of_ne (by omega : j ≠ out + 1),
      Function.update_of_ne (by omega : j ≠ out)]

theorem base_product {μ μ' : ℕ → ℤ} {a b out : ℕ} {as bs : List ℤ}
    (ha : Seg μ a as) (hb : Seg μ b bs)
    (hAlen : as.length = 1) (hBlen : bs.length = 1)
    (hzero : μ' out = μ a * μ b) (hone : μ' (out + 1) = 0) :
    ProductAt μ' out 1 as bs := by
  have hA := asPolynomial_head hAlen.le
  have hB := asPolynomial_head hBlen.le
  have hhead (xs : List ℤ) : xs.getD 0 0 = xs.headD 0 := by cases xs <;> rfl
  have hreadA : μ a = as.headD 0 := by
    simpa only [Nat.add_zero, hhead] using ha.getD (by omega : 0 < as.length) 0
  have hreadB : μ b = bs.headD 0 := by
    simpa only [Nat.add_zero, hhead] using hb.getD (by omega : 0 < bs.length) 0
  intro j hj
  rw [hA, hB, ← map_mul]
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · simpa only [Nat.add_zero, Polynomial.coeff_C_zero, hreadA, hreadB] using hzero
  · simpa only [Polynomial.coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0)] using hone

end BaseCase

@[simp] theorem window_sub (f g : ℕ → ℤ) (offset n j : ℕ) :
    window (fun i => f i - g i) offset n j =
      window f offset n j - window g offset n j := by
  unfold window
  split_ifs <;> simp

theorem ProductAt.window {μ : ℕ → ℤ} {out n : ℕ} {as bs : List ℤ}
    (hp : ProductAt μ out n as bs) (ha : as.length ≤ n) (hb : bs.length ≤ n)
    (offset j : ℕ) :
    window (fun i => μ (out + i)) offset (2 * n) j =
      (X ^ offset * (asPolynomial as * asPolynomial bs)).coeff j := by
  rw [Polynomial.coeff_X_pow_mul']
  unfold ThreeSum.LightKaratsuba.window
  by_cases ho : offset ≤ j
  · rw [if_pos ho]
    by_cases hj : j < offset + 2 * n
    · rw [if_pos ⟨ho, hj⟩]
      exact hp _ (by omega)
    · rw [if_neg (by omega : ¬ (offset ≤ j ∧ j < offset + 2 * n))]
      exact (product_coeff_zero ha hb (by omega : 2 * n ≤ j - offset)).symm
  · rw [if_neg ho, if_neg (by omega : ¬ (offset ≤ j ∧ j < offset + 2 * n))]

/-- The coefficient identity matched by the six actual joining passes. -/
theorem joined_product {μ : ℕ → ℤ} {work n half : ℕ} {as bs : List ℤ}
    (hhalf : 2 * half = n) (ha : as.length = n) (hb : bs.length = n)
    (h0 : ProductAt μ work half (as.take half) (bs.take half))
    (h2 : ProductAt μ (work + n) half (as.drop half) (bs.drop half))
    (hm : ProductAt μ (work + 2 * n) half
      (plus (as.take half) (as.drop half)) (plus (bs.take half) (bs.drop half)))
    (j : ℕ) : joined μ work n half j = (asPolynomial as * asPolynomial bs).coeff j := by
  have ha0 : (as.take half).length ≤ half := by simp
  have hb0 : (bs.take half).length ≤ half := by simp
  have ha1 : (as.drop half).length ≤ half := by simp only [List.length_drop, ha]; omega
  have hb1 : (bs.drop half).length ≤ half := by simp only [List.length_drop, hb]; omega
  have has : (plus (as.take half) (as.drop half)).length ≤ half := by
    simpa only [length_plus] using max_le ha0 ha1
  have hbs : (plus (bs.take half) (bs.drop half)).length ≤ half := by
    simpa only [length_plus] using max_le hb0 hb1
  have hw0 := h0.window ha0 hb0 0 j
  have hw0m := h0.window ha0 hb0 half j
  have hw2m := h2.window ha1 hb1 half j
  have hw2 := h2.window ha1 hb1 n j
  have hwm := hm.window has hbs half j
  rw [hhalf] at hw0 hw0m hw2m hw2 hwm
  unfold joined
  rw [window_sub, window_sub, hw0, hwm, hw0m, hw2m, hw2]
  simp only [pow_zero, one_mul]
  have hp :
      asPolynomial (as.take half) * asPolynomial (bs.take half) +
        (X ^ half * (asPolynomial (plus (as.take half) (as.drop half)) *
          asPolynomial (plus (bs.take half) (bs.drop half))) -
         X ^ half * (asPolynomial (as.take half) * asPolynomial (bs.take half)) -
         X ^ half * (asPolynomial (as.drop half) * asPolynomial (bs.drop half))) +
        X ^ n * (asPolynomial (as.drop half) * asPolynomial (bs.drop half)) =
      asPolynomial as * asPolynomial bs := by
    rw [asPolynomial_plus, asPolynomial_plus]
    conv_rhs => rw [asPolynomial_split half as, asPolynomial_split half bs]
    rw [← hhalf, two_mul, pow_add]
    ring
  simpa only [Polynomial.coeff_add, Polynomial.coeff_sub] using
    congrArg (fun p : Polynomial ℤ => p.coeff j) hp

theorem wordBound_monoU {n U V : ℕ} (hUV : U ≤ V) : wordBound n U ≤ wordBound n V := by
  unfold wordBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : U + 1 ≤ V + 1) 2)

theorem wordBound_child (m U : ℕ) : wordBound m (2 * U) ≤ wordBound (2 * m) U := by
  unfold wordBound
  have hu : (2 * U + 1) ^ 2 ≤ (2 * (U + 1)) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc
    _ ≤ 128 * m ^ 3 * (2 * (U + 1)) ^ 2 := Nat.mul_le_mul_left _ hu
    _ ≤ _ := by ring_nf; omega

theorem wordBound_ge_twice (n U : ℕ) (hn : 0 < n) : 2 * U ≤ wordBound n U := by
  have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have hu : U ≤ (U + 1) ^ 2 := by nlinarith
  have hm := Nat.mul_le_mul_left ((U + 1) ^ 2) hn3
  unfold wordBound
  nlinarith

theorem ten_temp_le_word (n U : ℕ) (hn : 0 < n) :
    10 * (4 * n * U ^ 2) ≤ wordBound n U := by
  have hn3 : n ≤ n ^ 3 := by nlinarith [Nat.one_le_pow 2 n hn]
  have hu : U ^ 2 ≤ (U + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hm := Nat.mul_le_mul hn3 hu
  unfold wordBound
  nlinarith

theorem linear_plus_segment {μ μ' : ℕ → ℤ} {a b out n : ℕ} {as bs : List ℤ}
    (ha : Seg μ a as) (hb : Seg μ b bs) (hAlen : as.length = n) (hBlen : bs.length = n)
    (hwrite : ∀ i < n, μ' (out + i) = μ (a + i) + 1 * μ (b + i)) :
    Seg μ' out (plus as bs) := by
  intro i hi
  have hin : i < n := by simpa only [length_plus, hAlen, hBlen, max_self] using hi
  rw [← List.getD_eq_getElem _ 0 hi, plus_getD,
    ← ha.getD (by omega : i < as.length) 0, ← hb.getD (by omega : i < bs.length) 0]
  simpa only [one_mul] using hwrite i hin

theorem ProductAt.bound {μ : ℕ → ℤ} {out n : ℕ} {as bs : List ℤ} {U : ℤ}
    (hp : ProductAt μ out n as bs) (ha : as.length ≤ n) (hb : bs.length ≤ n)
    (hA : CoeffBound as U) (hB : CoeffBound bs U) :
    ∀ j < 2 * n, |μ (out + j)| ≤ 2 * (n : ℤ) * U ^ 2 := by
  intro j hj
  rw [hp j hj]
  exact product_coeff_bound ha hb hA hB j

theorem ProductAt.congr {μ μ' : ℕ → ℤ} {out n : ℕ} {as bs : List ℤ}
    (hp : ProductAt μ out n as bs)
    (he : ∀ j < 2 * n, μ' (out + j) = μ (out + j)) :
    ProductAt μ' out n as bs := fun j hj => (he j hj).trans (hp j hj)

section RecursiveExecution

variable {lim : Limits} {P : Program} {pSelf pHalf pLinear pFill : ℕ}

set_option maxHeartbeats 2000000 in
theorem recurse_ends (C : Procs P pSelf pHalf pLinear pFill)
    {d k m a b out work U : ℕ} {as bs : List ℤ} {μ : ℕ → ℤ}
    (hmPow : m = 2 ^ k) (hw : (lim.space : ℤ) ≤ lim.word)
    (hAlen : as.length = 2 * m) (hBlen : bs.length = 2 * m)
    (hAseg : Seg μ a as) (hBseg : Seg μ b bs)
    (hA : CoeffBound as (U : ℤ)) (hB : CoeffBound bs (U : ℤ))
    (haf : a + 2 * m ≤ work) (hbf : b + 2 * m ≤ work)
    (hof : out + 2 * (2 * m) ≤ work) (hspace : work + 8 * (2 * m) ≤ lim.space)
    (hword : (wordBound (2 * m) U : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (ih : ∀ (a' b' out' work' U' : ℕ) (as' bs' : List ℤ) (μ' : ℕ → ℤ),
      as'.length = m → bs'.length = m → Seg μ' a' as' → Seg μ' b' bs' →
      CoeffBound as' (U' : ℤ) → CoeffBound bs' (U' : ℤ) →
      a' + m ≤ work' → b' + m ≤ work' → out' + 2 * m ≤ work' →
      work' + 8 * m ≤ lim.space → (wordBound m U' : ℤ) ≤ lim.word →
      Meets lim P pSelf (d + 1) [m, a', b', out', work'] μ' (time k)
        (fun _ μ'' => Result μ' out' m work' as' bs' μ'')) :
    Ends lim P d (recurseBody pSelf pHalf pLinear pFill)
      ⟨frame [2 * m, a, b, out, work], μ⟩ (time (k + 1) - 4)
      (fun σ' => Result μ out (2 * m) work as bs σ'.mem) := by
  have hm : 0 < m := hmPow ▸ Nat.pow_pos (by decide)
  have hAU0 := hA.take m
  have hAU1 := hA.drop m
  have hBU0 := hB.take m
  have hBU1 := hB.drop m
  have hAs : CoeffBound (plus (as.take m) (as.drop m)) ((2 * U : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, two_mul, Nat.cast_add] using hAU0.plus hAU1
  have hBs : CoeffBound (plus (bs.take m) (bs.drop m)) ((2 * U : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, two_mul, Nat.cast_add] using hBU0.plus hBU1
  have ha0 : (as.take m).length = m := by simp only [List.length_take, hAlen]; omega
  have ha1 : (as.drop m).length = m := by simp only [List.length_drop, hAlen]; omega
  have hb0 : (bs.take m).length = m := by simp only [List.length_take, hBlen]; omega
  have hb1 : (bs.drop m).length = m := by simp only [List.length_drop, hBlen]; omega
  have has : (plus (as.take m) (as.drop m)).length = m := by simp only [length_plus, ha0, ha1, max_self]
  have hbs : (plus (bs.take m) (bs.drop m)).length = m := by simp only [length_plus, hb0, hb1, max_self]
  have hword2 : 2 * (U : ℤ) ≤ lim.word := by
    have hh : 2 * (U : ℤ) ≤ wordBound (2 * m) U := by
      exact_mod_cast wordBound_ge_twice (2 * m) U (by omega)
    exact hh.trans hword
  have hchild2 : (wordBound m (2 * U) : ℤ) ≤ lim.word := by
    have hc : (wordBound m (2 * U) : ℤ) ≤ wordBound (2 * m) U := by
      exact_mod_cast wordBound_child m U
    exact hc.trans hword
  have hchild1 : (wordBound m U : ℤ) ≤ lim.word := by
    have hc : (wordBound m U : ℤ) ≤ wordBound m (2 * U) := by
      exact_mod_cast wordBound_monoU (n := m) (by omega : U ≤ 2 * U)
    exact hc.trans hchild2
  have hhalfeq : (2 * m + 1) / 2 = m := by omega
  have hhalfword : ((2 * m + 1 : ℕ) : ℤ) ≤ lim.word := by
    have hh : ((2 * m + 1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show 2 * m + 1 ≤ lim.space by omega)
    exact hh.trans hw
  have hhalf := half_meets (lim := lim) (d := d + 1) C.half μ (h := 2 * m) hhalfword
  simp only [halfTime, hhalfeq] at hhalf
  unfold recurseBody
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hhalf _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hhalf ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro _ μ₀ ⟨rfl, hμ₀⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₀
  have hsA0 := hAseg.take m
  have hsA1 := hAseg.drop m
  have hsumA := LightArray.linear_bounded_meets (d := d + 1) C.linear
    (μ := μ) (srcA := a) (srcB := a + m) (dst := work + 3 * (2 * m))
    (n := m) (U := U) (c := 1) hw (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by norm_num) hword2
    (fun i hi => ⟨by rw [hsA0.getD (by omega) 0]; exact hAU0 i,
      by rw [hsA1.getD (by omega) 0]; exact hAU1 i⟩)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsumA _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsumA ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hrA, hkA⟩; try with_unfolding_none refine Ends.skip ?_))
  have hsuma := linear_plus_segment hsA0 hsA1 ha0 ha1 hrA
  have hBseg1 : Seg μ₁ b bs := hBseg.congr (fun i hi => hkA _ (by omega))
  have hsB0 := hBseg1.take m
  have hsB1 := hBseg1.drop m
  have hsumB := LightArray.linear_bounded_meets (d := d + 1) C.linear
    (μ := μ₁) (srcA := b) (srcB := b + m) (dst := work + 3 * (2 * m) + m)
    (n := m) (U := U) (c := 1) hw (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by norm_num) hword2
    (fun i hi => ⟨by rw [hsB0.getD (by omega) 0]; exact hBU0 i,
      by rw [hsB1.getD (by omega) 0]; exact hBU1 i⟩)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsumB _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsumB ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hrB, hkB⟩; try with_unfolding_none refine Ends.skip ?_))
  have hsumb := linear_plus_segment hsB0 hsB1 hb0 hb1 hrB
  have hsuma2 : Seg μ₂ (work + 3 * (2 * m)) (plus (as.take m) (as.drop m)) :=
    hsuma.congr (fun i hi => hkB _ (by omega))
  have hAseg2 : Seg μ₂ a as := hAseg.congr (fun i hi => (hkB _ (by omega)).trans (hkA _ (by omega)))
  have hBseg2 : Seg μ₂ b bs := hBseg1.congr (fun i hi => hkB _ (by omega))
  have hprod0 := ih a b work (work + 4 * (2 * m)) U (as.take m) (bs.take m) μ₂
    ha0 hb0 (hAseg2.take m) (hBseg2.take m) hAU0 hBU0
    (by omega) (by omega) (by omega) (by omega) hchild1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hprod0 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hprod0 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₃ ⟨hp0, hkp0⟩; try with_unfolding_none refine Ends.skip ?_))
  have hAseg3 : Seg μ₃ a as := hAseg2.congr (fun i hi => hkp0 _ ⟨by omega, by omega⟩)
  have hBseg3 : Seg μ₃ b bs := hBseg2.congr (fun i hi => hkp0 _ ⟨by omega, by omega⟩)
  have hprod2 := ih (a + m) (b + m) (work + 2 * m) (work + 4 * (2 * m)) U
    (as.drop m) (bs.drop m) μ₃ ha1 hb1 (hAseg3.drop m) (hBseg3.drop m) hAU1 hBU1
    (by omega) (by omega) (by omega) (by omega) hchild1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hprod2 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hprod2 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₄ ⟨hp2, hkp2⟩; try with_unfolding_none refine Ends.skip ?_))
  have hp04 : ProductAt μ₄ work m (as.take m) (bs.take m) :=
    hp0.congr (fun j hj => hkp2 _ ⟨by omega, by omega⟩)
  have hsuma4 : Seg μ₄ (work + 3 * (2 * m)) (plus (as.take m) (as.drop m)) :=
    hsuma2.congr (fun i hi =>
      (hkp2 _ ⟨by omega, by omega⟩).trans (hkp0 _ ⟨by omega, by omega⟩))
  have hsumb4 : Seg μ₄ (work + 3 * (2 * m) + m) (plus (bs.take m) (bs.drop m)) :=
    hsumb.congr (fun i hi =>
      (hkp2 _ ⟨by omega, by omega⟩).trans (hkp0 _ ⟨by omega, by omega⟩))
  have hprodm := ih (work + 3 * (2 * m)) (work + 3 * (2 * m) + m)
    (work + 2 * (2 * m)) (work + 4 * (2 * m)) (2 * U)
    (plus (as.take m) (as.drop m)) (plus (bs.take m) (bs.drop m)) μ₄
    has hbs hsuma4 hsumb4 hAs hBs
    (by omega) (by omega) (by omega) (by omega) hchild2
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hprodm _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hprodm ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₅ ⟨hpm, hkpm⟩; try with_unfolding_none refine Ends.skip ?_))
  have hp05 : ProductAt μ₅ work m (as.take m) (bs.take m) :=
    hp04.congr (fun j hj => hkpm _ ⟨by omega, by omega⟩)
  have hp25 : ProductAt μ₅ (work + 2 * m) m (as.drop m) (bs.drop m) :=
    hp2.congr (fun j hj => hkpm _ ⟨by omega, by omega⟩)
  have htword : 10 * ((4 * (2 * m) * U ^ 2 : ℕ) : ℤ) ≤ lim.word := by
    have hh : 10 * ((4 * (2 * m) * U ^ 2 : ℕ) : ℤ) ≤ wordBound (2 * m) U := by
      exact_mod_cast ten_temp_le_word (2 * m) U (by omega)
    exact hh.trans hword
  have htemp : ∀ i < 2 * m,
      |μ₅ (work + i)| ≤ (4 * (2 * m) * U ^ 2 : ℕ) ∧
      |μ₅ (work + 2 * m + i)| ≤ (4 * (2 * m) * U ^ 2 : ℕ) ∧
      |μ₅ (work + 2 * (2 * m) + i)| ≤ (4 * (2 * m) * U ^ 2 : ℕ) := by
    intro i hi
    have h₀ := hp05.bound ha0.le hb0.le hAU0 hBU0 i hi
    have h₂ := hp25.bound ha1.le hb1.le hAU1 hBU1 i hi
    have hₘ := hpm.bound has.le hbs.le hAs hBs i hi
    push_cast at hₘ ⊢
    constructor
    · nlinarith [sq_nonneg (U : ℤ)]
    constructor
    · nlinarith [sq_nonneg (U : ℤ)]
    · nlinarith
  refine (join_ends C.linear C.fill (n := 2 * m) (half := m) (U := 4 * (2 * m) * U ^ 2)
    (by omega) rfl hw hof (by omega) htword htemp hd).mono
      (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, joinTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, joinTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))) ?_
  intro σ' hj
  constructor
  · intro j hjj
    exact (hj.1 j hjj).trans (joined_product rfl hAlen hBlen hp05 hp25 hpm j)
  · intro j hjj
    rw [hj.2 j hjj, hkpm j ⟨by omega, by omega⟩, hkp2 j ⟨by omega, by omega⟩,
      hkp0 j ⟨by omega, by omega⟩, hkB j (by omega), hkA j (by omega)]

end RecursiveExecution

section CompleteProcedure

variable {lim : Limits} {P : Program} {pSelf pHalf pLinear pFill : ℕ}

/-- Correctness, preservation, word safety, call depth, and actual Light
step count for the fixed recursive multiplication procedure. -/
theorem meets (C : Procs P pSelf pHalf pLinear pFill)
    (hw : (lim.space : ℤ) ≤ lim.word)
    {k a b out work U : ℕ} {as bs : List ℤ} {μ : ℕ → ℤ}
    (hAlen : as.length = 2 ^ k) (hBlen : bs.length = 2 ^ k)
    (hAseg : Seg μ a as) (hBseg : Seg μ b bs)
    (hA : CoeffBound as (U : ℤ)) (hB : CoeffBound bs (U : ℤ))
    (haf : a + 2 ^ k ≤ work) (hbf : b + 2 ^ k ≤ work)
    (hof : out + 2 * 2 ^ k ≤ work) (hspace : work + 8 * 2 ^ k ≤ lim.space)
    (hword : (wordBound (2 ^ k) U : ℤ) ≤ lim.word) :
    ∀ d, d + k + 1 ≤ lim.depth →
      Meets lim P pSelf d [2 ^ k, a, b, out, work] μ (time k)
        (fun _ μ' => Result μ out (2 ^ k) work as bs μ') := by
  induction k generalizing a b out work U as bs μ with
  | zero =>
    simp only [pow_zero] at hAlen hBlen haf hbf hof hspace hword ⊢
    intro d hd
    have hvA : |μ a| ≤ (U : ℤ) := by
      have hr := hAseg.getD (by omega : 0 < as.length) 0
      simpa only [← hr, Nat.add_zero] using hA 0
    have hvB : |μ b| ≤ (U : ℤ) := by
      have hr := hBseg.getD (by omega : 0 < bs.length) 0
      simpa only [← hr, Nat.add_zero] using hB 0
    have hp : |μ a * μ b| ≤ (U : ℤ) ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul hvA hvB (abs_nonneg _) (Nat.cast_nonneg U)
    have hpw : (U : ℤ) ^ 2 ≤ lim.word := by
      have hh : 10 * ((4 * 1 * U ^ 2 : ℕ) : ℤ) ≤ wordBound 1 U := by
        exact_mod_cast ten_temp_le_word 1 U (by decide)
      push_cast at hh
      nlinarith only [hh, hword, sq_nonneg (U : ℤ)]
    have hbases := base_ends (P := P) (d := d) (a := a) (b := b) (out := out) (work := work)
      hw (by omega) (by omega) (by omega) (hp.trans hpw)
    refine Meets.of_body C.self ?_
    unfold body
    refine Ends.iteLast (fun hc => False.elim (by simpa using hc)) (fun _ => ?_)
      (hT := by simp [time, Cond.cost, Expr.cost])
    refine hbases.mono (by norm_num [time, Cond.cost, Expr.cost]) ?_
    intro σ' hr
    exact ⟨base_product hAseg hBseg hAlen hBlen hr.1 hr.2.1,
      fun j hj => hr.2.2 j hj.2⟩
  | succ k ih =>
    intro d hd
    have hp : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
    have hpZ : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by norm_num) k
    have he : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    have heZ : (2 : ℤ) ^ (k + 1) = 2 * ((2 ^ k : ℕ) : ℤ) := by
      push_cast
      rw [pow_succ, mul_comm]
    rw [he] at hAlen hBlen haf hbf hof hspace hword ⊢
    rw [heZ]
    refine Meets.of_body C.self ?_
    unfold body
    refine Ends.iteLast (fun _ => ?_) (fun hc => ?_)
      (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega))))
    · exact recurse_ends C rfl hw hAlen hBlen hAseg hBseg hA hB
        haf hbf hof hspace hword (by omega)
        (fun a' b' out' work' U' as' bs' μ' hla hlb hsa hsb hba hbb
          hfa hfb hfo hsp hwo =>
          ih hla hlb hsa hsb hba hbb hfa hfb hfo hsp hwo (d + 1) (by omega))
    · have hfalse : ¬ (1 : ℤ) < 2 * (2 : ℤ) ^ k := by simpa using hc
      have hone : (1 : ℤ) ≤ (2 : ℤ) ^ k := hpZ
      omega

/-- One fixed finite program, independent of all input sizes and values. -/
def program : Program := [body 0 1 2 3, halfBody, LightArray.linearBody, fillBody]

theorem program_procs : Procs program 0 1 2 3 := ⟨rfl, rfl, rfl, rfl⟩

theorem program_meets (hw : (lim.space : ℤ) ≤ lim.word)
    {k a b out work U : ℕ} {as bs : List ℤ} {μ : ℕ → ℤ}
    (hAlen : as.length = 2 ^ k) (hBlen : bs.length = 2 ^ k)
    (hAseg : Seg μ a as) (hBseg : Seg μ b bs)
    (hA : CoeffBound as (U : ℤ)) (hB : CoeffBound bs (U : ℤ))
    (haf : a + 2 ^ k ≤ work) (hbf : b + 2 ^ k ≤ work)
    (hof : out + 2 * 2 ^ k ≤ work) (hspace : work + 8 * 2 ^ k ≤ lim.space)
    (hword : (wordBound (2 ^ k) U : ℤ) ≤ lim.word)
    (d : ℕ) (hd : d + k + 1 ≤ lim.depth) :
    Meets lim program 0 d [2 ^ k, a, b, out, work] μ (time k)
      (fun _ μ' => Result μ out (2 ^ k) work as bs μ') :=
  meets program_procs hw hAlen hBlen hAseg hBseg hA hB haf hbf hof hspace hword d hd

end CompleteProcedure

end ThreeSum.LightKaratsuba
end

section
/-! unit: Submission.ThreeSum.KaratsubaInterface (from Submission/Submission/ThreeSum/KaratsubaInterface.lean) -/

/-!
# Arbitrary-length interface for the verified multiplication routine

These exact inequalities convert a requested positive coefficient length
to its power-of-two capacity. Polynomial padding preserves the represented
product. The fifth-power bounds include any fixed linear preparation and
folding overhead, so no real-exponent oracle is needed for the time bound.
-/

namespace ThreeSum.KaratsubaInterface

open ThreeSum.Karatsuba ThreeSum.LightKaratsuba Polynomial

def capacity (p : ℕ) : ℕ := 2 ^ Nat.clog 2 p

theorem le_capacity (p : ℕ) : p ≤ capacity p := Nat.le_pow_clog (by decide) p

theorem capacity_lt_twice {p : ℕ} (hp : 0 < p) : capacity p < 2 * p := by
  by_cases h1 : p = 1
  · subst p
    norm_num [capacity]
  have hp1 : 1 < p := by omega
  have hk : 0 < Nat.clog 2 p := Nat.clog_pos (by decide) hp1
  have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp1
  rw [Nat.pred_eq_sub_one] at hpred
  calc
    capacity p = 2 * 2 ^ (Nat.clog 2 p - 1) := by
      unfold capacity
      conv_lhs =>
        rw [show Nat.clog 2 p = (Nat.clog 2 p - 1) + 1 by omega, pow_succ]
      rw [Nat.mul_comm]
    _ < 2 * p := Nat.mul_lt_mul_of_pos_left hpred (by decide)

theorem capacity_pos (p : ℕ) : 0 < capacity p := Nat.pow_pos (by decide)

theorem time_with_linear_bound (k c : ℕ) :
    time k + c * 2 ^ k + c ≤ (2530 + 2 * c) * 3 ^ k := by
  have ht := time_le k
  have hn : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  have hmc := Nat.mul_le_mul_left c hn
  have hc := Nat.mul_le_mul_left c (Nat.one_le_pow k 3 (by decide))
  nlinarith

theorem time_with_linear_fifth_power (k c : ℕ) :
    (time k + c * 2 ^ k + c) ^ 5 ≤ (2530 + 2 * c) ^ 5 * (2 ^ k) ^ 8 := by
  have ht := Nat.pow_le_pow_left (time_with_linear_bound k c) 5
  have hp := Nat.pow_le_pow_left (show (3 : ℕ) ^ 5 ≤ 2 ^ 8 by norm_num) k
  calc
    _ ≤ ((2530 + 2 * c) * 3 ^ k) ^ 5 := ht
    _ = (2530 + 2 * c) ^ 5 * (3 ^ 5) ^ k := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 5, pow_mul]
    _ ≤ (2530 + 2 * c) ^ 5 * (2 ^ 8) ^ k := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [← pow_mul, Nat.mul_comm 8 k, pow_mul]

/-- The exact exponent certificate for length `p`: time to the fifth power
is bounded by a fixed constant times `p^8`, including linear overhead. -/
theorem rounded_time_fifth_power {p : ℕ} (hp : 0 < p) (c : ℕ) :
    (time (Nat.clog 2 p) + c * capacity p + c) ^ 5 ≤
      ((2530 + 2 * c) ^ 5 * 2 ^ 8) * p ^ 8 := by
  have ht := time_with_linear_fifth_power (Nat.clog 2 p) c
  have hn := Nat.pow_le_pow_left (capacity_lt_twice hp).le 8
  calc
    _ ≤ (2530 + 2 * c) ^ 5 * capacity p ^ 8 := ht
    _ ≤ (2530 + 2 * c) ^ 5 * (2 * p) ^ 8 := Nat.mul_le_mul_left _ hn
    _ = _ := by rw [mul_pow, mul_assoc]

theorem rounded_word_bound {p : ℕ} (hp : 0 < p) (U : ℕ) :
    wordBound (capacity p) U ≤ 1024 * p ^ 3 * (U + 1) ^ 2 := by
  have hn := Nat.pow_le_pow_left (capacity_lt_twice hp).le 3
  unfold wordBound
  calc
    _ ≤ 128 * (2 * p) ^ 3 * (U + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
    _ = _ := by ring

def pad (n : ℕ) (as : List ℤ) : List ℤ := as ++ List.replicate (n - as.length) 0

theorem pad_length {n : ℕ} {as : List ℤ} (ha : as.length ≤ n) : (pad n as).length = n := by
  simp only [pad, List.length_append, List.length_replicate]
  omega

theorem polynomial_append (as bs : List ℤ) :
    asPolynomial (as ++ bs) = asPolynomial as + X ^ as.length * asPolynomial bs := by
  induction as with
  | nil => simp [asPolynomial]
  | cons a as ih =>
    simp only [List.cons_append, asPolynomial, List.length_cons, ih, pow_succ]
    ring

theorem polynomial_replicate_zero (n : ℕ) : asPolynomial (List.replicate n (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, asPolynomial, map_zero, ih, mul_zero, add_zero]

theorem polynomial_pad (n : ℕ) (as : List ℤ) : asPolynomial (pad n as) = asPolynomial as := by
  rw [pad, polynomial_append, polynomial_replicate_zero, mul_zero, add_zero]

theorem pad_bound {n : ℕ} {as : List ℤ} {U : ℤ} (hA : CoeffBound as U) :
    CoeffBound (pad n as) U := by
  intro j
  rw [← asPolynomial_coeff, polynomial_pad, asPolynomial_coeff]
  exact hA j

end ThreeSum.KaratsubaInterface
end

section
/-! unit: Submission.ThreeSum.LightCapacity (from Submission/Submission/ThreeSum/LightCapacity.lean) -/

/-!
# Computing the polynomial capacity in the benchmark language

This is the doubling loop used by the upstream `clog2` procedure, with its
power returned instead of its exponent. The actual machine therefore computes
the requested power-of-two capacity; the capacity is not supplied as advice.
-/

namespace ThreeSum.LightCapacity

open Light ThreeSum.KaratsubaInterface

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  (Stmt.seq (
  .set 1 (k 0) ) (Stmt.seq (
  .set 2 (k 1) ) (Stmt.seq (
  .while ((Cond.lt (v 2 ) ( v 0))) (
    (Stmt.seq (
    .set 2 ((Expr.op Op.add (v 2 ) ( v 2))) ) (
    .set 1 ((Expr.op Op.add (v 1 ) ( k 1)))))) ) (
  .set 0 (v 2)
))))

def time (p : ℕ) : ℕ := 12 * Nat.clog 2 p + 10

theorem meets {pMain p : ℕ} (hmain : P[pMain]? = some body)
    (μ : ℕ → ℤ) (hp : 0 < p)
    (hword : ((2*p+1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pMain d [p] μ (time p)
      (fun r μ' => r = (capacity p : ℤ) ∧ μ' = μ) := by
  have hle := le_capacity p
  have hcap : (capacity p : ℤ) ≤ lim.word := by
    have hh : capacity p ≤ 2*p+1 := by have := capacity_lt_twice hp; omega
    have hhZ : (capacity p : ℤ) ≤ ((2*p+1 : ℕ) : ℤ) := by exact_mod_cast hh
    exact hhZ.trans hword
  unfold capacity at hle hcap ⊢
  refine Meets.of_body hmain ?_
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [p, i, (2^i : ℕ)], μ⟩)
    (Nat.clog 2 p) (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt : 2^i < p := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hip : i < p := lt_trans (Nat.lt_pow_self (by norm_num)) hlt
    rw [show 2^(i+1) = 2^i + 2^i by ring]
    generalize 2^i = q at hlt
    exact ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),
      by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 2^Nat.clog 2 p = q at hle hcap ⊢
    refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), ?_⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (q : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

def program : Program := [body]

theorem program_meets {p : ℕ} (μ : ℕ → ℤ) (hp : 0 < p)
    (hword : ((2*p+1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim program 0 d [p] μ (time p)
      (fun r μ' => r = (capacity p : ℤ) ∧ μ' = μ) :=
  meets rfl μ hp hword

end ThreeSum.LightCapacity
end

section
/-! unit: Submission.ThreeSum.LightCyclic (from Submission/Submission/ThreeSum/LightCyclic.lean) -/

/-!
# Costed folding of the verified polynomial product

The ordinary linear array procedure adds coefficients `r` and `r+p` for
each output residue. Its specification is the exact natural cyclic
correlation, including histogram multiplicities.
-/

namespace ThreeSum.LightCyclic

open Light Karatsuba CyclicFold LightKaratsuba

variable {lim : Limits} {P : Program} {d : ℕ}

theorem fold_meets {pLinear : ℕ} (hLinear : P[pLinear]? = some LightArray.linearBody)
    {μ : ℕ → ℤ} {src dst n p U : ℕ} {as bs : List ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ n)
    (hsrc : src + 2*n ≤ lim.space) (hdst : dst + p ≤ lim.space)
    (hsep : Apart src (2*n) dst p)
    (ha : as.length ≤ p) (hb : bs.length ≤ p)
    (hA : CoeffBound as (U : ℤ)) (hB : CoeffBound bs (U : ℤ))
    (hprod : ProductAt μ src n (padTo n as) (padTo n bs))
    (hword : 4 * (p : ℤ) * (U : ℤ)^2 ≤ lim.word) :
    Meets lim P pLinear d [src, src+p, dst, p, 1] μ (LightArray.linearTime p)
      fun _ μ' => (∀ r < p, μ' (dst+r) = cyclic p as bs r) ∧
        SameOutside μ μ' dst p := by
  have hfirst (r : ℕ) (hr : r < p) :
      μ (src+r) = (asPolynomial as * asPolynomial bs).coeff r := by
    simpa only [asPolynomial_padTo] using hprod r (by omega)
  have hsecond (r : ℕ) (hr : r < p) :
      μ (src+p+r) = (asPolynomial as * asPolynomial bs).coeff (r+p) := by
    simpa only [asPolynomial_padTo, Nat.add_assoc, Nat.add_comm p r] using
      hprod (r+p) (by omega)
  have hc (r : ℕ) :
      |(asPolynomial as * asPolynomial bs).coeff r| ≤ (2*p*U^2 : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      product_coeff_bound ha hb hA hB r
  have h := LightArray.linear_bounded_meets (d := d) (μ := μ)
    (srcA := src) (srcB := src+p) (dst := dst) (n := p) (U := 2*p*U^2) (c := 1)
    hLinear hw (by omega) (by omega) hdst (Or.inr (by omega)) (Or.inr (by omega))
    (by norm_num) (by push_cast; nlinarith) (by
      intro r hr
      rw [hfirst r hr, hsecond r hr]
      exact ⟨hc r, hc (r+p)⟩)
  apply h.mono le_rfl
  intro res μ' hpost
  refine ⟨?_, hpost.2⟩
  intro r hr
  rw [hpost.1 r hr, one_mul, hfirst r hr, hsecond r hr]
  exact fold_product as bs p r ha hb hr

theorem fold_correlation_meets {pLinear : ℕ}
    (hLinear : P[pLinear]? = some LightArray.linearBody)
    {μ : ℕ → ℤ} {src dst n p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ n)
    (hsrc : src + 2*n ≤ lim.space) (hdst : dst + p ≤ lim.space)
    (hsep : Apart src (2*n) dst p)
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (hprod : ProductAt μ src n (padTo n (vector p F))
      (padTo n (vector p (fun z => H (-z)))))
    (hword : 4 * (p : ℤ) * (U : ℤ)^2 ≤ lim.word) :
    Meets lim P pLinear d [src, src+p, dst, p, 1] μ (LightArray.linearTime p)
      fun _ μ' => (∀ r < p, μ' (dst+r) =
        (Balancing.correlation F H (r : ZMod p) : ℤ)) ∧ SameOutside μ μ' dst p := by
  apply (fold_meets hLinear hw hpn hsrc hdst hsep
    (le_of_eq (vector_length _ _)) (le_of_eq (vector_length _ _)) hA hB hprod hword).mono le_rfl
  intro res μ' hpost
  refine ⟨?_, hpost.2⟩
  intro r hr
  rw [hpost.1 r hr]
  exact cyclic_correlation F H r hr

/-- Arguments: capacity, left array, right array, product array, output
array, Karatsuba scratch, and cyclic modulus. -/
def body (pMultiply pLinear : ℕ) : Stmt :=
  (Stmt.seq (
  .call pMultiply [v 0, v 1, v 2, v 3, v 5] 7 ) (
  .call pLinear [v 3, (Expr.op Op.add ( v 3 ) ( v 6)), v 4, v 6, k 1] 7
))

def combinedTime (k p : ℕ) : ℕ := LightKaratsuba.time k + LightArray.linearTime p + 100

theorem correlation_meets {pThis pMultiply pHalf pLinear pFill : ℕ}
    (hThis : P[pThis]? = some (body pMultiply pLinear))
    (C : LightKaratsuba.Procs P pMultiply pHalf pLinear pFill)
    {μ : ℕ → ℤ} {k a b prod dst work p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ 2^k)
    (hAseg : Seg μ a (padTo (2^k) (vector p F)))
    (hBseg : Seg μ b (padTo (2^k) (vector p (fun z => H (-z)))))
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (haf : a + 2^k ≤ work) (hbf : b + 2^k ≤ work)
    (hpf : prod + 2*2^k ≤ work) (hdf : dst+p ≤ work)
    (hsep : Apart prod (2*2^k) dst p)
    (hspace : work+8*2^k ≤ lim.space)
    (hword : (LightKaratsuba.wordBound (2^k) U : ℤ) ≤ lim.word)
    (hd : d+k+2 ≤ lim.depth) :
    Meets lim P pThis d [2^k, a, b, prod, dst, work, p] μ (combinedTime k p)
      fun _ μ' => (∀ r < p, μ' (dst+r) =
        (Balancing.correlation F H (r : ZMod p) : ℤ)) ∧
        (∀ j < work, (j < prod ∨ prod+2*2^k ≤ j) →
          (j < dst ∨ dst+p ≤ j) → μ' j = μ j) := by
  have hn : 0 < (2 : ℕ)^k := Nat.pow_pos (by decide)
  have hAlen : (padTo (2^k) (vector p F)).length = 2^k :=
    padTo_length _ _ (by rw [vector_length]; exact hpn)
  have hBlen : (padTo (2^k) (vector p (fun z => H (-z)))).length = 2^k :=
    padTo_length _ _ (by rw [vector_length]; exact hpn)
  have hfoldword : 4 * (p : ℤ) * (U : ℤ)^2 ≤ lim.word := by
    have ht := LightKaratsuba.ten_temp_le_word (2^k) U hn
    have hpU := Nat.mul_le_mul_right (U^2) (Nat.mul_le_mul_left 4 hpn)
    have ht' : 4*p*U^2 ≤ LightKaratsuba.wordBound (2^k) U := by nlinarith
    exact (by exact_mod_cast ht' : 4 * (p : ℤ) * (U : ℤ)^2 ≤
      (LightKaratsuba.wordBound (2^k) U : ℤ)).trans hword
  apply Meets.of_body hThis
  unfold body combinedTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightKaratsuba.meets C hw hAlen hBlen hAseg hBseg (coeffBound_padTo hA (2^k)) (coeffBound_padTo hB (2^k)) haf hbf hpf hspace hword (d+1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightKaratsuba.meets C hw hAlen hBlen hAseg hBseg (coeffBound_padTo hA (2^k)) (coeffBound_padTo hB (2^k)) haf hbf hpf hspace hword (d+1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro res μ₁ hK; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((fold_correlation_meets C.linear (μ := μ₁) (n := 2^k) F H hw hpn (by omega) (by omega) hsep hA hB hK.1 hfoldword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (fold_correlation_meets C.linear (μ := μ₁) (n := 2^k) F H hw hpn (by omega) (by omega) hsep hA hB hK.1 hfoldword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro res₂ μ₂ hF; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hF.1, ?_⟩
  intro j hj hpj hdj
  exact (hF.2 j hdj).trans (hK.2 j ⟨hj, hpj⟩)

theorem combinedTime_bound (k p : ℕ) (hp : p ≤ 2^k) :
    combinedTime k p ≤ LightKaratsuba.time k + 106 * 2^k + 106 := by
  unfold combinedTime LightArray.linearTime
  omega

/-- A fixed five-procedure program: correlation, multiplication, half,
linear combination, and fill. -/
def program : Program :=
  [body 1 3, LightKaratsuba.body 1 2 3 4, halfBody, LightArray.linearBody, fillBody]

theorem program_procs : LightKaratsuba.Procs program 1 2 3 4 := ⟨rfl, rfl, rfl, rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {k a b prod dst work p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ 2^k)
    (hAseg : Seg μ a (padTo (2^k) (vector p F)))
    (hBseg : Seg μ b (padTo (2^k) (vector p (fun z => H (-z)))))
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (haf : a + 2^k ≤ work) (hbf : b + 2^k ≤ work)
    (hpf : prod + 2*2^k ≤ work) (hdf : dst+p ≤ work)
    (hsep : Apart prod (2*2^k) dst p)
    (hspace : work+8*2^k ≤ lim.space)
    (hword : (LightKaratsuba.wordBound (2^k) U : ℤ) ≤ lim.word)
    (hd : d+k+2 ≤ lim.depth) :
    Meets lim program 0 d [2^k, a, b, prod, dst, work, p] μ (combinedTime k p)
      (fun _ μ' => (∀ r < p, μ' (dst+r) =
        (Balancing.correlation F H (r : ZMod p) : ℤ)) ∧
        (∀ j < work, (j < prod ∨ prod+2*2^k ≤ j) →
          (j < dst ∨ dst+p ≤ j) → μ' j = μ j)) :=
  correlation_meets rfl program_procs F H hw hpn hAseg hBseg hA hB
    haf hbf hpf hdf hsep hspace hword hd

theorem rounded_time_fifth_power {p : ℕ} (hp : 0 < p) :
    combinedTime (Nat.clog 2 p) p ^ 5 ≤
      ((2530+2*106)^5 * 2^8) * p^8 := by
  exact (Nat.pow_le_pow_left
    (combinedTime_bound _ _ (KaratsubaInterface.le_capacity p)) 5).trans
      (KaratsubaInterface.rounded_time_fifth_power hp 106)

end ThreeSum.LightCyclic
end

section
/-! unit: Submission.ThreeSum.LightModuloCounts (from Submission/Submission/ThreeSum/LightModuloCounts.lean) -/

/-!
# A complete modular triple-counting procedure

Starting with three arrays of original signed integers and a positive modulus,
this fixed procedure computes its own power-of-two capacity, builds two padded
histograms, multiplies them with Karatsuba, folds the product into a correlation,
and looks up the residues of the A array. The result is exactly the modular
triple count used by the prime-score construction, including all multiplicities.
-/

namespace ThreeSum.LightModuloCounts

open Light ThreeSum.LightResidues ThreeSum.LightResidueHistogram
open ThreeSum.KaratsubaInterface ThreeSum.CyclicFold

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Arguments: A, B, C, their three lengths, modulus, maximum length, scratch.
Local 9 holds the computed capacity; 10--14 are scratch-region pointers. -/
def body (pCapacity pHist pCyclic pResidues pLookup : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCapacity [v 6] 9 ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 8 ) ( v 9))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (v 8 ) ( (Expr.op Op.mul (k 2 ) ( v 9))))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.add (v 8 ) ( (Expr.op Op.mul (k 3 ) ( v 9))))) ) (Stmt.seq (
  .set 13 ((Expr.op Op.add (v 8 ) ( (Expr.op Op.mul (k 5 ) ( v 9))))) ) (Stmt.seq (
  .set 14 ((Expr.op Op.add (v 13 ) ( v 7))) ) (Stmt.seq (
  .call pHist [v 1, v 11, v 4, v 6, v 9, v 13, v 14, (Expr.op Op.sub ( k 0 ) ( k 1))] 15 ) (Stmt.seq (
  .call pHist [v 2, v 10, v 5, v 6, v 9, v 13, v 14, k 1] 15 ) (Stmt.seq (
  .call pCyclic [v 9, v 10, v 11, v 12, v 8, v 14, v 6] 15 ) (Stmt.seq (
  .call pResidues [v 0, v 13, v 3, v 6, v 14, k 1] 15 ) (
  .call pLookup [v 13, v 8, v 3, v 6] 0
)))))))))))

def time (p nA nB nC U : ℕ) : ℕ :=
  LightCapacity.time p + LightResidueHistogram.time nB (capacity p) U +
    LightResidueHistogram.time nC (capacity p) U +
    LightCyclic.combinedTime (Nat.clog 2 p) p +
    residuesTime nA U + LightLookupSum.time nA + 400

def space (free p N U : ℕ) : ℕ :=
  free + 13 * capacity p + N + Nat.log 2 (U+1) + 2

def word (p N U : ℕ) : ℕ :=
  LightKaratsuba.wordBound (capacity p) N + 4*U + 4*p + 16 + N^3

theorem meets {pMain pCapacity pHist pCyclic pResidues pEmod
    pHistogram pMultiply pHalf pLinear pFill pLookup : ℕ}
    (hmain : P[pMain]? = some (body pCapacity pHist pCyclic pResidues pLookup))
    (hcap : P[pCapacity]? = some LightCapacity.body)
    (hhist : P[pHist]? = some (LightResidueHistogram.body pResidues pHistogram))
    (hres : P[pResidues]? = some (residuesBody pEmod))
    (hem : P[pEmod]? = some emodBody)
    (hcount : P[pHistogram]? = some (LightHistogram.histogramBody pFill))
    (hcyclic : P[pCyclic]? = some (LightCyclic.body pMultiply pLinear))
    (K : LightKaratsuba.Procs P pMultiply pHalf pLinear pFill)
    (hlookup : P[pLookup]? = some LightLookupSum.body)
    {μ : ℕ → ℤ} {a b c nA nB nC p N free U : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free p N U ≤ lim.space)
    (hword : (word p N U : ℤ) ≤ lim.word)
    (hd : d + Nat.clog 2 p + 3 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,p,N,free] μ (time p nA nB nC U)
      fun r μ' =>
        r = (ModuloCounts.count p nA nB nC
          (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) : ℤ) ∧
          Kept μ μ' free := by
  haveI : NeZero p := ⟨hp.ne'⟩
  let q := capacity p
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hpq : p ≤ q := le_capacity p
  have hspace' : free+13*q+N+Nat.log 2 (U+1)+2 ≤ lim.space := hspace
  have hkw : (LightKaratsuba.wordBound q N : ℤ) ≤ lim.word := by
    have hh : LightKaratsuba.wordBound q N ≤ word p N U := by
      dsimp [word, q]
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hew : (4*U+4*p+16 : ℤ) ≤ lim.word := by
    have hh : 4*U+4*p+16 ≤ word p N U := by unfold word; omega
    have hhZ := (Int.ofNat_le.mpr hh).trans hword
    exact_mod_cast hhZ
  have hcw : ((2*p+1 : ℕ) : ℤ) ≤ lim.word := by
    push_cast
    omega
  have hsumword : ((nA*(nB*nC) : ℕ) : ℤ) ≤ lim.word := by
    have hprod : nA*(nB*nC) ≤ N^3 := by
      calc
        _ ≤ N*(N*N) := Nat.mul_le_mul hnA (Nat.mul_le_mul hnB hnC)
        _ = _ := by ring
    have hh : N^3 ≤ word p N U := by unfold word; omega
    exact (Int.ofNat_le.mpr (hprod.trans hh)).trans hword
  let F := signedHistogram p 1 (fun i => μ (c+i)) nC
  let H := signedHistogram p 1 (fun i => μ (b+i)) nB
  have hHneg : signedHistogram p (-1) (fun i => μ (b+i)) nB = (fun z => H (-z)) := by
    funext z
    exact signedHistogram_neg p _ _ z
  have hFbound : Karatsuba.CoeffBound (vector p F) (N : ℤ) := by
    have hh := padded_histogram_bound (p := p) 1 (fun i => μ (c+i)) nC 0
    simp only [padTo, Nat.zero_sub, List.replicate_zero, List.append_nil] at hh
    intro i
    exact (hh i).trans (by exact_mod_cast hnC)
  have hHbound : Karatsuba.CoeffBound (vector p (fun z => H (-z))) (N : ℤ) := by
    have hh := padded_histogram_bound (p := p) (-1) (fun i => μ (b+i)) nB 0
    simp only [padTo, Nat.zero_sub, List.replicate_zero, List.append_nil] at hh
    rw [hHneg] at hh
    intro i
    exact (hh i).trans (Int.ofNat_le.mpr hnB)
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightCapacity.meets hcap μ hp hcw) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightCapacity.meets hcap μ hp hcw) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro capVal μ₀ ⟨hcapacity, hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₀
  subst capVal
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+2*q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+3*q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+5*q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+5*q+N) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightResidueHistogram.meets (d := d+1) (src := b) (dst := free+2*q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := -1) hhist hres hem hcount K.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hB) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightResidueHistogram.meets (d := d+1) (src := b) (dst := free+2*q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := -1) hhist hres hem hcount K.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hB) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hBseg, hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  rw [hHneg] at hBseg
  have hCread (i : ℕ) (hi : i < nC) : μ₁ (c+i) = μ (c+i) :=
    hkeep₁ _ ⟨by omega, by left; omega⟩
  have hC₁ : ∀ i < nC, |μ₁ (c+i)| ≤ (U : ℤ) := by
    intro i hi
    rw [hCread i hi]
    exact hC i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightResidueHistogram.meets (d := d+1) (src := c) (dst := free+q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := 1) hhist hres hem hcount K.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hC₁) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightResidueHistogram.meets (d := d+1) (src := c) (dst := free+q) (codes := free+5*q) (work := free+5*q+N) (cap := q) (c := 1) hhist hres hem hcount K.fill hw (by omega) hp hpq (by omega) (by omega) (by omega) (by omega) (by norm_num) hew hC₁) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hCseg, hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hCeq := ModuloCounts.signedHistogram_congr (p := p) (c := 1) hCread
  rw [hCeq] at hCseg
  have hBseg₂ : Seg μ₂ (free+2*q) (padTo q (vector p (fun z => H (-z)))) := by
    intro i hi
    have hlen : (padTo q (vector p (fun z => H (-z)))).length = q :=
      padTo_length _ _ (by rw [vector_length]; exact hpq)
    have hiq : i < q := by omega
    rw [hkeep₂ _ ⟨by omega, by right; omega⟩]
    exact hBseg i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightCyclic.correlation_meets (d := d+1) (k := Nat.clog 2 p) (a := free+q) (b := free+2*q) (prod := free+3*q) (dst := free) (work := free+5*q+N) hcyclic K F H hw hpq hCseg hBseg₂ hFbound hHbound (by change free+q+q ≤ free+5*q+N; omega) (by change free+2*q+q ≤ free+5*q+N; omega) (by change free+3*q+2*q ≤ free+5*q+N; omega) (by omega) (by right; change free+p ≤ free+3*q; omega) (by change free+5*q+N+8*q ≤ lim.space; omega) hkw (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightCyclic.correlation_meets (d := d+1) (k := Nat.clog 2 p) (a := free+q) (b := free+2*q) (prod := free+3*q) (dst := free) (work := free+5*q+N) hcyclic K F H hw hpq hCseg hBseg₂ hFbound hHbound (by change free+q+q ≤ free+5*q+N; omega) (by change free+2*q+q ≤ free+5*q+N; omega) (by change free+3*q+2*q ≤ free+5*q+N; omega) (by omega) (by right; change free+p ≤ free+3*q; omega) (by change free+5*q+N+8*q ≤ lim.space; omega) hkw (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro _ μ₃ ⟨hcorr, hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeepOriginal (i : ℕ) (hi : i < free) : μ₃ i = μ i := by
    rw [hkeep₃ i (by omega) (by left; omega) (by left; omega)]
    exact (hkeep₂ i ⟨by omega, by left; omega⟩).trans
      (hkeep₁ i ⟨by omega, by left; omega⟩)
  have hAread (i : ℕ) (hi : i < nA) : μ₃ (a+i) = μ (a+i) :=
    hkeepOriginal _ (by omega)
  have hA₃ : ∀ i < nA, |μ₃ (a+i)| ≤ (U : ℤ) := by
    intro i hi
    rw [hAread i hi]
    exact hA i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((residues_meets (d := d+1) (src := a) (dst := free+5*q) (work := free+5*q+N) (c := 1) hres hem hw (by omega) hp (by omega) (by omega) (by omega) (by left; omega) (by norm_num) hew hA₃) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (residues_meets (d := d+1) (src := a) (dst := free+5*q) (work := free+5*q+N) (c := 1) hres hem hw (by omega) hp (by omega) (by omega) (by omega) (by left; omega) (by norm_num) hew hA₃) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro _ μ₄ ⟨hkeys, hkeep₄⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeys₄ (i : ℕ) (hi : i < nA) :
      μ₄ (free+5*q+i) = (residue p 1 (μ (a+i)) : ℤ) := by
    rw [hkeys i hi, hAread i hi]
  have hcorr₄ (r : ℕ) (hr : r < p) :
      μ₄ (free+r) = (Balancing.correlation F H (r : ZMod p) : ℤ) := by
    rw [hkeep₄ _ ⟨by omega, by left; omega⟩, hcorr r hr]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightLookupSum.meets (d := d+1) (keys := free+5*q) (table := free) (n := nA) (p := p) (B := nB*nC) hlookup (fun i => residue p 1 (μ (a+i))) (fun r => Balancing.correlation F H (r : ZMod p)) hw (by omega) (by omega) hkeys₄ (fun i hi => residue_lt hp 1 (μ (a+i))) hcorr₄ (fun r hr => ModuloCounts.correlation_le nB nC _ _ _) hsumword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightLookupSum.meets (d := d+1) (keys := free+5*q) (table := free) (n := nA) (p := p) (B := nB*nC) hlookup (fun i => residue p 1 (μ (a+i))) (fun r => Balancing.correlation F H (r : ZMod p)) hw (by omega) (by omega) hkeys₄ (fun i hi => residue_lt hp 1 (μ (a+i))) hcorr₄ (fun r hr => ModuloCounts.correlation_le nB nC _ _ _) hsumword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [q, capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, q, capacity] <;> omega)
      on_goal -1 => (rintro result μ₅ ⟨hresult, hmem₅⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₅
  refine ⟨?_, ?_⟩
  · change result = _
    rw [hresult, ModuloCounts.count_eq_correlation]
    congr 1
    unfold LightLookupSum.prefixSum
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [residue_zmod hp]
    simp only [one_mul]
    rfl
  · intro i hi
    exact (hkeep₄ i ⟨by omega, by left; omega⟩).trans (hkeepOriginal i hi)

/-- Every procedure reference is tied to concrete notation, including the
recursive multiplication closure. This structure contains no semantic oracle. -/
structure Procs (P : Program) (pMain : ℕ) where
  pCapacity : ℕ
  pHist : ℕ
  pCyclic : ℕ
  pResidues : ℕ
  pEmod : ℕ
  pHistogram : ℕ
  pMultiply : ℕ
  pHalf : ℕ
  pLinear : ℕ
  pFill : ℕ
  pLookup : ℕ
  main : P[pMain]? = some (body pCapacity pHist pCyclic pResidues pLookup)
  capacity : P[pCapacity]? = some LightCapacity.body
  hist : P[pHist]? = some (LightResidueHistogram.body pResidues pHistogram)
  residues : P[pResidues]? = some (residuesBody pEmod)
  emod : P[pEmod]? = some emodBody
  histogram : P[pHistogram]? = some (LightHistogram.histogramBody pFill)
  cyclic : P[pCyclic]? = some (LightCyclic.body pMultiply pLinear)
  multiply : LightKaratsuba.Procs P pMultiply pHalf pLinear pFill
  lookup : P[pLookup]? = some LightLookupSum.body

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {a b c nA nB nC p N free U : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free p N U ≤ lim.space)
    (hword : (word p N U : ℤ) ≤ lim.word)
    (hd : d + Nat.clog 2 p + 3 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,p,N,free] μ (time p nA nB nC U)
      (fun r μ' =>
        r = (ModuloCounts.count p nA nB nC
          (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) : ℤ) ∧
          Kept μ μ' free) :=
  LightModuloCounts.meets C.main C.capacity C.hist C.residues C.emod C.histogram
    C.cyclic C.multiply C.lookup hw hp ha hb hc hnA hnB hnC hspace hword hd hA hB hC

def program : Program :=
  [body 1 2 6 3 11, LightCapacity.body, LightResidueHistogram.body 3 5,
    residuesBody 4, emodBody, LightHistogram.histogramBody 10, LightCyclic.body 7 9,
    LightKaratsuba.body 7 8 9 10, halfBody, LightArray.linearBody, fillBody,
    LightLookupSum.body]

def program_procs : Procs program 0 where
  pCapacity := 1
  pHist := 2
  pCyclic := 6
  pResidues := 3
  pEmod := 4
  pHistogram := 5
  pMultiply := 7
  pHalf := 8
  pLinear := 9
  pFill := 10
  pLookup := 11
  main := rfl
  capacity := rfl
  hist := rfl
  residues := rfl
  emod := rfl
  histogram := rfl
  cyclic := rfl
  multiply := ⟨rfl, rfl, rfl, rfl⟩
  lookup := rfl

theorem program_meets
    {μ : ℕ → ℤ} {a b c nA nB nC p N free U : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free p N U ≤ lim.space)
    (hword : (word p N U : ℤ) ≤ lim.word)
    (hd : d + Nat.clog 2 p + 3 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [a,b,c,nA,nB,nC,p,N,free] μ (time p nA nB nC U)
      (fun r μ' =>
        r = (ModuloCounts.count p nA nB nC
          (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) : ℤ) ∧
          Kept μ μ' free) :=
  program_procs.meets hw hp ha hb hc hnA hnB hnC hspace hword hd hA hB hC

end ThreeSum.LightModuloCounts
end

section
/-! unit: Submission.ThreeSum.ModuloRuntime (from Submission/Submission/ThreeSum/ModuloRuntime.lean) -/

/-!
# Uniform bounds for repeated modular-counting calls

A caller may reserve resources for the largest modulus it will use. These
lemmas relate that reservation to the exact costed program contract.
-/

namespace ThreeSum.ModuloRuntime

open LightModuloCounts KaratsubaInterface

theorem capacity_mono {p q : ℕ} (h : p ≤ q) : capacity p ≤ capacity q := by
  exact Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 h)

theorem karatsuba_time_mono : Monotone LightKaratsuba.time := by
  apply monotone_nat_of_le_succ
  intro k
  rw [LightKaratsuba.time]
  omega

theorem time_mono {p q : ℕ} (h : p ≤ q) (nA nB nC U : ℕ) :
    time p nA nB nC U ≤ time q nA nB nC U := by
  have hc := capacity_mono h
  have hl := Nat.clog_mono_right 2 h
  have ht := karatsuba_time_mono hl
  unfold time LightCapacity.time LightResidueHistogram.time
    LightHistogram.histogramTime LightCyclic.combinedTime
  simp only [Light.fillTime, LightArray.linearTime]
  omega

theorem space_mono {p q : ℕ} (h : p ≤ q) (free N U : ℕ) :
    space free p N U ≤ space free q N U := by
  have hc := capacity_mono h
  unfold space
  omega

theorem word_mono {p q : ℕ} (h : p ≤ q) (N U : ℕ) :
    word p N U ≤ word q N U := by
  have hc := Nat.pow_le_pow_left (capacity_mono h) 3
  have hk : LightKaratsuba.wordBound (capacity p) N ≤
      LightKaratsuba.wordBound (capacity q) N := by
    unfold LightKaratsuba.wordBound
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hc)
  unfold word
  omega

theorem depth_mono {p q : ℕ} (h : p ≤ q) (d : ℕ) :
    d+Nat.clog 2 p+3 ≤ d+Nat.clog 2 q+3 := by
  have hlog := Nat.clog_mono_right 2 h
  omega

/-- Uniform invocation of the actual modular-counting program. -/
theorem meets_bounded {lim : Light.Limits} {P : Light.Program} {d pMain : ℕ}
    (C : LightModuloCounts.Procs P pMain)
    {μ : ℕ → ℤ} {a b c nA nB nC p maxMod N free U : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p) (hm : p ≤ maxMod)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free maxMod N U ≤ lim.space)
    (hword : (word maxMod N U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+3 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ)) :
    Light.Meets lim P pMain d [a,b,c,nA,nB,nC,p,N,free] μ
      (time maxMod nA nB nC U)
      (fun r μ' =>
        r = (ModuloCounts.count p nA nB nC
          (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) : ℤ) ∧
          Light.Kept μ μ' free) := by
  apply (C.meets hw hp ha hb hc hnA hnB hnC
    ((space_mono hm free N U).trans hspace)
    ((Int.ofNat_le.mpr (word_mono hm N U)).trans hword)
    ((depth_mono hm d).trans hd) hA hB hC).mono (time_mono hm nA nB nC U)
  intro r μ' hpost
  exact hpost

end ThreeSum.ModuloRuntime
end

section
/-! unit: Submission.ThreeSum.LightMinimum (from Submission/Submission/ThreeSum/LightMinimum.lean) -/

/-!
# A finite array minimum scan in the benchmark language

The selected index is a deterministic left-to-right minimum. Its value
can therefore instantiate the exact mean bound for offset balancing.
-/

namespace ThreeSum.LightMinimum

open Light

def least (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if f n < f (least f n) then n else least f n

theorem least_lt (f : ℕ → ℤ) {n : ℕ} (hn : 0 < n) : least f n < n := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simp [least]
      | succ n =>
          have h := ih (by omega)
          unfold least
          split <;> omega

theorem least_lt_of_le (f : ℕ → ℤ) {j n : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    least f j < n := by
  by_cases h : j = 0
  · simp [h, least, hn]
  · exact (least_lt f (by omega)).trans_le hj

theorem least_value_le (f : ℕ → ℤ) (n i : ℕ) (hi : i < n) :
    f (least f n) ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : f n < f (least f n)
      · rw [least, if_pos h]
        by_cases hin : i < n
        · exact h.le.trans (ih hin)
        · have he : i = n := by omega
          simp [he]
      · rw [least, if_neg h]
        by_cases hin : i < n
        · exact ih hin
        · have he : i = n := by omega
          simpa only [he] using le_of_not_gt h

def scanBody : Stmt :=
  .ite ((Cond.lt (M ((Expr.op Op.add (v 0 ) ( v 3))) ) ( M ((Expr.op Op.add (v 0 ) ( v 2)))))) (.set 2 (v 3)) .skip

def body : Stmt :=
  (Stmt.seq (
  .set 2 (k 0) ) (Stmt.seq (
  .for 3 (v 1) scanBody ) (
  .set 0 (v 2)
)))

def time (n : ℕ) : ℕ := 32*n + 20

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p : ℕ} (hp : P[p]? = some body)
    {μ : ℕ → ℤ} {src n : ℕ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : 0 < n)
    (hsrc : src+n ≤ lim.space)
    (hread : ∀ i < n, μ (src+i) = f i) :
    Meets lim P p d [src, n] μ (time n)
      fun r μ' => r = (least f n : ℤ) ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 28*n+6)
    (Q := fun σ => σ = ⟨frame [(src : ℤ), n, least f n, n], μ⟩)
    (fun j σ => σ = ⟨frame [(src : ℤ), n, least f j, j], μ⟩) n 20
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · simp [least, update_frame_setLocal]
  · rintro j _ hj _ rfl
    have hbest : least f j < n := least_lt_of_le f hn (by omega)
    have hjread := hread j hj
    have hbread := hread (least f j) hbest
    unfold scanBody
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · have hcmp : f j < f (least f j) := by simpa [hjread, hbread] using hc
      refine Ends.setLast ?_ (hs := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
      simp [least, hcmp, update_frame_setLocal]
    · have hcmp : ¬ f j < f (least f j) := by simpa [hjread, hbread] using hc
      apply Ends.skip
      simp [least, hcmp, update_frame_setLocal]
  · intro σ hcounter hshape
    exact hshape
  · rintro j _ hj _ rfl
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · intro σ hshape
    rw [hshape]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (least f n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

end ThreeSum.LightMinimum
end

section
/-! unit: Submission.ThreeSum.LightBalancedOffset (from Submission/Submission/ThreeSum/LightBalancedOffset.lean) -/

/-!
# An actual minimum scan of the fast cyclic correlation

The returned offset obeys the exact mean bound for the supplied histograms.
The choice is made by a fixed program, not by an existential witness in the
proof. The histograms themselves are the procedure's array inputs.
-/

namespace ThreeSum.LightBalancedOffset

open Light Karatsuba CyclicFold LightKaratsuba Finset
open scoped BigOperators

def offset {p : ℕ} [NeZero p] (F H : ZMod p → ℕ) : ℕ :=
  LightMinimum.least (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) p

theorem offset_lt {p : ℕ} [NeZero p] (F H : ZMod p → ℕ) : offset F H < p :=
  LightMinimum.least_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))

theorem offset_balanced {p : ℕ} [NeZero p] (F H : ZMod p → ℕ) :
    p * Balancing.correlation F H (offset F H : ZMod p) ≤
      (∑ z, F z) * (∑ z, H z) := by
  obtain ⟨z, hz⟩ := Balancing.exists_balanced_offset F H
  have hmin := LightMinimum.least_value_le
    (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) p z.val (ZMod.val_lt z)
  have hminNat : Balancing.correlation F H (offset F H : ZMod p) ≤
      Balancing.correlation F H z := by
    simpa only [offset, ZMod.natCast_zmod_val, Nat.cast_le] using hmin
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard] at hz
  exact (Nat.mul_le_mul_left p hminNat).trans hz

def body (pCyclic pMinimum : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCyclic [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 7 ) (
  .call pMinimum [v 4, v 6] 0
))

def time (k p : ℕ) : ℕ :=
  LightCyclic.combinedTime k p + LightMinimum.time p + 100

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pCyclic pMinimum pMultiply pHalf pLinear pFill : ℕ}
    (hmain : P[pMain]? = some (body pCyclic pMinimum))
    (hcyclic : P[pCyclic]? = some (LightCyclic.body pMultiply pLinear))
    (hminimum : P[pMinimum]? = some LightMinimum.body)
    (K : LightKaratsuba.Procs P pMultiply pHalf pLinear pFill)
    {μ : ℕ → ℤ} {k a b prod dst work p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ 2^k)
    (hAseg : Seg μ a (padTo (2^k) (vector p F)))
    (hBseg : Seg μ b (padTo (2^k) (vector p (fun z => H (-z)))))
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (haf : a+2^k ≤ work) (hbf : b+2^k ≤ work)
    (hpf : prod+2*2^k ≤ work) (hdf : dst+p ≤ work)
    (hsep : Apart prod (2*2^k) dst p)
    (hspace : work+8*2^k ≤ lim.space)
    (hword : (LightKaratsuba.wordBound (2^k) U : ℤ) ≤ lim.word)
    (hd : d+k+3 ≤ lim.depth) :
    Meets lim P pMain d [2^k,a,b,prod,dst,work,p] μ (time k p)
      fun r μ' => r = (offset F H : ℤ) ∧
        (∀ j < work, (j < prod ∨ prod+2*2^k ≤ j) →
          (j < dst ∨ dst+p ≤ j) → μ' j = μ j) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightCyclic.correlation_meets (d := d+1) hcyclic K F H hw hpn hAseg hBseg hA hB haf hbf hpf hdf hsep hspace hword (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightCyclic.correlation_meets (d := d+1) hcyclic K F H hw hpn hAseg hBseg hA hB haf hbf hpf hdf hsep hspace hword (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hcorr, hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightMinimum.meets (d := d+1) (src := dst) (n := p) hminimum (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) hw hp (by omega) hcorr) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightMinimum.meets (d := d+1) (src := dst) (n := p) hminimum (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) hw hp (by omega) hcorr) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hresult, hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  exact ⟨by change result = _; exact hresult, hkeep⟩

def program : Program :=
  [body 1 6, LightCyclic.body 2 4, LightKaratsuba.body 2 3 4 5,
    halfBody, LightArray.linearBody, fillBody, LightMinimum.body]

theorem program_meets
    {μ : ℕ → ℤ} {k a b prod dst work p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ 2^k)
    (hAseg : Seg μ a (padTo (2^k) (vector p F)))
    (hBseg : Seg μ b (padTo (2^k) (vector p (fun z => H (-z)))))
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (haf : a+2^k ≤ work) (hbf : b+2^k ≤ work)
    (hpf : prod+2*2^k ≤ work) (hdf : dst+p ≤ work)
    (hsep : Apart prod (2*2^k) dst p)
    (hspace : work+8*2^k ≤ lim.space)
    (hword : (LightKaratsuba.wordBound (2^k) U : ℤ) ≤ lim.word)
    (hd : d+k+3 ≤ lim.depth) :
    Meets lim program 0 d [2^k,a,b,prod,dst,work,p] μ (time k p)
      (fun r μ' => r = (offset F H : ℤ) ∧
        (∀ j < work, (j < prod ∨ prod+2*2^k ≤ j) →
          (j < dst ∨ dst+p ≤ j) → μ' j = μ j)) :=
  meets rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ F H hw hpn
    hAseg hBseg hA hB haf hbf hpf hdf hsep hspace hword hd

theorem time_bound (k p : ℕ) (hp : p ≤ 2^k) :
    time k p ≤ LightKaratsuba.time k + 226*2^k + 226 := by
  unfold time LightCyclic.combinedTime LightMinimum.time LightArray.linearTime
  omega

theorem rounded_time_fifth_power {p : ℕ} (hp : 0 < p) :
    time (Nat.clog 2 p) p ^ 5 ≤ ((2530+2*226)^5*2^8)*p^8 := by
  exact (Nat.pow_le_pow_left (time_bound _ _ (KaratsubaInterface.le_capacity p)) 5).trans
    (KaratsubaInterface.rounded_time_fifth_power hp 226)

end ThreeSum.LightBalancedOffset
end

section
/-! unit: Submission.ThreeSum.ModuloCosts (from Submission/Submission/ThreeSum/ModuloCosts.lean) -/

/-!
# Finite arithmetic-operation bounds for the complete counting backend

The only input-size dependence outside the Karatsuba term is the number of
original elements times their remainder bit budget. Histogram initialization,
capacity computation and folding are included in the displayed constant.
-/

namespace ThreeSum.ModuloCosts

open KaratsubaInterface

def roundedPower (p : ℕ) : ℕ := 3 ^ Nat.clog 2 p

theorem capacity_le_roundedPower (p : ℕ) : capacity p ≤ roundedPower p :=
  Nat.pow_le_pow_left (by decide) _

theorem log_le_roundedPower (p : ℕ) : Nat.clog 2 p ≤ roundedPower p :=
  (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (capacity_le_roundedPower p)

theorem time_bound (p nA nB nC N U : ℕ)
    (ha : nA ≤ N) (hb : nB ≤ N) (hc : nC ≤ N) :
    LightModuloCounts.time p nA nB nC U ≤
      10000 * (roundedPower p + N*(Nat.log 2 (U+1)+1) + 1) := by
  have hcap := capacity_le_roundedPower p
  have hlog := log_le_roundedPower p
  have hp := (le_capacity p).trans hcap
  have hK : LightKaratsuba.time (Nat.clog 2 p) ≤ 2530*roundedPower p :=
    LightKaratsuba.time_le _
  have hNa := Nat.mul_le_mul_right (Nat.log 2 (U+1)+1) ha
  have hNb := Nat.mul_le_mul_right (Nat.log 2 (U+1)+1) hb
  have hNc := Nat.mul_le_mul_right (Nat.log 2 (U+1)+1) hc
  unfold LightModuloCounts.time LightCapacity.time LightResidueHistogram.time
    LightHistogram.histogramTime LightHistogram.countTime LightCyclic.combinedTime
    LightArray.linearTime LightResidues.residuesTime LightResidues.residueBudget
    LightLookupSum.time
  simp only [Light.fillTime]
  nlinarith

theorem roundedPower_fifth {p : ℕ} (hp : 0 < p) :
    roundedPower p ^ 5 ≤ 2^8*p^8 := by
  have ht : (3 : ℕ)^5 ≤ 2^8 := by norm_num
  calc
    _ = ((3 : ℕ)^5)^(Nat.clog 2 p) := by
      unfold roundedPower
      rw [← pow_mul, Nat.mul_comm (Nat.clog 2 p) 5, pow_mul]
    _ ≤ ((2 : ℕ)^8)^(Nat.clog 2 p) := Nat.pow_le_pow_left ht _
    _ = capacity p ^ 8 := by
      unfold capacity
      rw [← pow_mul, Nat.mul_comm 8 (Nat.clog 2 p), pow_mul]
    _ ≤ (2*p)^8 := Nat.pow_le_pow_left (capacity_lt_twice hp).le _
    _ = _ := by rw [mul_pow]

theorem balance_time_bound (p : ℕ) :
    LightBalancedOffset.time (Nat.clog 2 p) p ≤ 2982*roundedPower p := by
  exact (LightBalancedOffset.time_bound _ _ (le_capacity p)).trans
    (time_with_linear_bound (Nat.clog 2 p) 226)

end ThreeSum.ModuloCosts
end

section
/-! unit: Submission.ThreeSum.Parameters (from Submission/Submission/ThreeSum/Parameters.lean) -/

/-!
# Analytic and rational parameter certificate for the proposed 3SUM algorithm

This module certifies the real-variable inequalities and the resulting exponent ledger.
It does not by itself prove that an implementation has those costs: the reduction,
cover, encoding, reporting, arithmetic and machine-model lemmas are separate obligations.

All decimal-looking constants below are exact rational numbers. There are no numerical
oracles, admitted declarations, or native-code decision procedures in this certificate.
-/

noncomputable section

namespace ThreeSum.Parameters

open Set Real

set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- Binary entropy measured in bits. -/
noncomputable def entropy (t : ℝ) : ℝ := Real.binEntropy t / Real.log 2

/-- Half of the output-support exponent at `c = 256`. -/
noncomputable def E : ℝ := 128 * entropy (1 / 256)

/-- The vertex-multiplicity exponent of the trimmed cover at `c = 256`. -/
noncomputable def kappa : ℝ :=
  512 * entropy (1 / 512) - 256 * entropy (1 / 256) - 1

/-- Entropy loss when the output layer is reduced by a fraction `t`. -/
noncomputable def gamma (t : ℝ) : ℝ :=
  256 * entropy (1 / 256) - 256 * entropy ((1 - t) / 256)

/-- A rational polynomial below `gamma` on the interval used by the algorithm. -/
def phi (t : ℝ) : ℝ := 799 / 100 * t + 18 / 25 * t ^ 2 + 6 / 25 * t ^ 3

def phiDeriv (t : ℝ) : ℝ := 799 / 100 + 36 / 25 * t + 18 / 25 * t ^ 2

def epsilon : ℝ := 1 / 5
def bandShift : ℝ := -(1 / 20)
def boxSaving : ℝ := 191 / 1000
def terminalFraction : ℝ := 13 / 20
def entropyRatio : ℝ := 277 / 1000
def initialTheta : ℝ := 1 / 25
def tangentPoint : ℝ := 17 / 100
def kappaCap : ℝ := 3 / 2000
def certificateExponent : ℝ := 9809107 / 5000000
def targetExponent : ℝ := 981 / 500

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_two_lower : (2 / 3 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

theorem log_two_upper : Real.log 2 < (25 / 36 : ℝ) := by
  linarith [Real.log_two_lt_d9]

/-! ## Exact integer witnesses for the logarithmic comparisons -/

theorem power_255 : (2 : ℕ) ^ 799 < 255 ^ 100 := by norm_num

theorem power_tangent_left : (100 : ℕ) ^ 100 < 2 ^ 27 * 83 ^ 100 := by norm_num

theorem power_tangent_right :
    (10000 : ℕ) ^ 500 < 2 ^ 1413 * 1411 ^ 500 := by norm_num

theorem power_initial_entropy : (25 : ℕ) ^ 100 < 2 ^ 25 * 24 ^ 96 := by norm_num

theorem power_karatsuba : (3 : ℕ) ^ 5 < 2 ^ 8 := by norm_num

theorem log_255_lower : (799 / 100 : ℝ) * Real.log 2 < Real.log 255 := by
  have hp : (2 : ℝ) ^ 799 < 255 ^ 100 := by exact_mod_cast power_255
  have h := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ 799) hp
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

theorem karatsuba_log_bound : Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
  have hp : (3 : ℝ) ^ 5 < 2 ^ 8 := by exact_mod_cast power_karatsuba
  have h := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ 5) hp
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  apply (div_lt_iff₀ log_two_pos).2
  linarith

theorem entropy_eq (t : ℝ) :
    entropy t = (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
  simp only [entropy, Real.binEntropy, Real.log_inv]
  ring

private theorem log_256 : Real.log 256 = 8 * Real.log 2 := by
  have h := Real.log_pow (2 : ℝ) 8
  norm_num at h
  exact h

private theorem log_512 : Real.log 512 = 9 * Real.log 2 := by
  have h := Real.log_pow (2 : ℝ) 9
  norm_num at h
  exact h

theorem E_formula : E = 4 + 255 * Real.log (256 / 255) / (2 * Real.log 2) := by
  norm_num [E, entropy, Real.binEntropy]
  rw [log_256]
  field_simp
  ring

theorem E_bounds : (4 : ℝ) < E ∧ E < 19 / 4 := by
  have hpos : 0 < Real.log (256 / 255 : ℝ) := Real.log_pos (by norm_num)
  have hlt : Real.log (256 / 255 : ℝ) < 1 / 255 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 256 / 255)
      (by norm_num : (256 / 255 : ℝ) ≠ 1)
    norm_num at h
    exact h
  rw [E_formula]
  constructor
  · have : 0 < 255 * Real.log (256 / 255 : ℝ) / (2 * Real.log 2) := by positivity
    linarith
  · have : 255 * Real.log (256 / 255 : ℝ) / (2 * Real.log 2) < 3 / 4 := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)).2
      linarith [log_two_lower]
    linarith

/-- A one-term atanh estimate, proved by Mathlib's uniform remainder theorem. -/
theorem log_ratio_upper_one {x : ℝ} (hx : |x| < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x + 2 * |x| ^ 3 / (1 - x ^ 2) := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le hx 1)).2
  norm_num [Finset.sum_range_succ] at h
  rw [show 2 * |x| ^ 3 / (1 - x ^ 2) = 2 * (|x| ^ 3 / (1 - x ^ 2)) by ring]
  linarith

theorem kappa_formula :
    kappa * Real.log 2 =
      256 * Real.log (512 / 511) + 255 * Real.log (510 / 511) := by
  have h510 : Real.log (510 : ℝ) = Real.log 2 + Real.log 255 := by
    rw [show (510 : ℝ) = 2 * 255 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num [kappa, entropy, Real.binEntropy]
  rw [Real.log_div (by norm_num : (512 : ℝ) ≠ 0) (by norm_num : (511 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (256 : ℝ) ≠ 0) (by norm_num : (255 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (510 : ℝ) ≠ 0) (by norm_num : (511 : ℝ) ≠ 0),
    log_256, log_512, h510]
  field_simp
  ring

theorem kappa_bound : kappa < kappaCap := by
  have hp := log_ratio_upper_one (x := (1 / 1023 : ℝ)) (by norm_num)
  have hm := log_ratio_upper_one (x := -(1 / 1021 : ℝ)) (by norm_num)
  norm_num at hp hm
  have hnum : kappa * Real.log 2 ≤ (1 / 1021 : ℝ) := by
    rw [kappa_formula]
    linarith
  have hsmall : kappa * Real.log 2 < (3 / 2000) * Real.log 2 := by
    linarith [log_two_lower]
  exact (mul_lt_mul_iff_of_pos_right log_two_pos).mp hsmall

theorem kappa_positive : 0 < kappa := by
  have hp := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 1023 : ℝ)| < 1) 1)).1
  have hm := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(-(1 / 1021) : ℝ)| < 1) 1)).1
  norm_num [Finset.sum_range_succ] at hp hm
  have hnum : (1 / 1023 : ℝ) ≤ kappa * Real.log 2 := by
    rw [kappa_formula]
    linarith
  by_contra h
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) log_two_pos.le
  linarith

/-- Coefficients of the tangent to binary entropy at `17/100`. -/
noncomputable def tangentA : ℝ := (Real.log 100 - Real.log 83) / Real.log 2
noncomputable def tangentB : ℝ := (Real.log 83 - Real.log 17) / Real.log 2

theorem tangentA_bound : tangentA < (27 / 100 : ℝ) := by
  have hp : (100 : ℝ) ^ 100 < 2 ^ 27 * 83 ^ 100 := by
    exact_mod_cast power_tangent_left
  have h := Real.log_lt_log (by positivity : (0 : ℝ) < 100 ^ 100) hp
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ 27 ≠ 0)
    (by positivity : (83 : ℝ) ^ 100 ≠ 0)] at h
  simp only [Real.log_pow] at h
  norm_num at h
  apply (div_lt_iff₀ log_two_pos).2
  linarith

theorem tangentAB_bound : tangentA + tangentB / 2 < (1413 / 1000 : ℝ) := by
  have hp : (10000 : ℝ) ^ 500 < 2 ^ 1413 * 1411 ^ 500 := by
    exact_mod_cast power_tangent_right
  have h := Real.log_lt_log (by positivity : (0 : ℝ) < 10000 ^ 500) hp
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ 1413 ≠ 0)
    (by positivity : (1411 : ℝ) ^ 500 ≠ 0)] at h
  simp only [Real.log_pow] at h
  have h10000 : Real.log (10000 : ℝ) = 2 * Real.log 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h1411 : Real.log (1411 : ℝ) = Real.log 83 + Real.log 17 := by
    rw [show (1411 : ℝ) = 83 * 17 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h10000, h1411] at h
  norm_num at h
  have heq : tangentA + tangentB / 2 =
      (Real.log 100 - Real.log 83 / 2 - Real.log 17 / 2) / Real.log 2 := by
    unfold tangentA tangentB
    ring
  rw [heq, div_lt_iff₀ log_two_pos]
  linarith

theorem initial_entropy_bound : entropy initialTheta < (1 / 4 : ℝ) := by
  have hp : (25 : ℝ) ^ 100 < 2 ^ 25 * 24 ^ 96 := by
    exact_mod_cast power_initial_entropy
  have h := Real.log_lt_log (by positivity : (0 : ℝ) < 25 ^ 100) hp
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ 25 ≠ 0)
    (by positivity : (24 : ℝ) ^ 96 ≠ 0)] at h
  simp only [Real.log_pow] at h
  norm_num at h
  norm_num [initialTheta, entropy, Real.binEntropy]
  rw [Real.log_div (by norm_num : (25 : ℝ) ≠ 0) (by norm_num : (24 : ℝ) ≠ 0),
    div_lt_iff₀ log_two_pos]
  linarith

/-! ## Exact rational inequalities for the schedule -/

theorem phi_zero : phi 0 = 0 := by norm_num [phi]

theorem phi_half : phi (1 / 2) = (841 / 200 : ℝ) := by norm_num [phi]

theorem phi_initial : boxSaving - 2 * bandShift < phi initialTheta := by
  norm_num [boxSaving, bandShift, phi, initialTheta]

theorem schedule_maximum :
    (boxSaving - 2 * bandShift + terminalFraction) / (1 - terminalFraction)
      = (941 / 350 : ℝ) := by
  norm_num [boxSaving, bandShift, terminalFraction]

theorem schedule_room : (941 / 350 : ℝ) < phi (1 / 2) := by norm_num [phi]

theorem phi_derivative_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    phiDeriv t ≤ (889 / 100 : ℝ) := by
  dsimp [phiDeriv]
  have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  nlinarith [ht.1, ht.2]

theorem phi_derivative_lt_nine {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    phiDeriv t < 9 := lt_of_le_of_lt (phi_derivative_bound ht) (by norm_num)

theorem tangent_left_polynomial :
    entropyRatio * (1 + phi tangentPoint - tangentPoint * phiDeriv tangentPoint)
      = (1691143447 / 6250000000 : ℝ) := by
  norm_num [entropyRatio, tangentPoint, phi, phiDeriv]

theorem tangent_right_polynomial :
    entropyRatio * (1 + phi tangentPoint + (1 / 2 - tangentPoint) * phiDeriv tangentPoint)
      = (4418702061 / 3125000000 : ℝ) := by
  norm_num [entropyRatio, tangentPoint, phi, phiDeriv]

theorem tangent_left_margin :
    (27 / 100 : ℝ) < entropyRatio *
      (1 + phi tangentPoint - tangentPoint * phiDeriv tangentPoint) := by
  rw [tangent_left_polynomial]
  norm_num

theorem tangent_right_margin :
    (1413 / 1000 : ℝ) < entropyRatio *
      (1 + phi tangentPoint + (1 / 2 - tangentPoint) * phiDeriv tangentPoint) := by
  rw [tangent_right_polynomial]
  norm_num

theorem entropy_tangent {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    entropy t ≤ tangentA + tangentB * t := by
  have hu : (17 / 100 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hd := Real.hasDerivAt_binEntropy (p := (17 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hconc := Real.strictConcave_binEntropy.concaveOn
  have htan : Real.binEntropy t ≤ Real.binEntropy (17 / 100) +
      (t - 17 / 100) * (Real.log (1 - 17 / 100) - Real.log (17 / 100)) := by
    rcases lt_trichotomy t (17 / 100) with h | h | h
    · have hs := hconc.le_slope_of_hasDerivAt ht hu h hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      nlinarith
    · subst t
      simp
    · have hs := hconc.slope_le_of_hasDerivAt hu ht h hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      nlinarith
  have heq : Real.binEntropy (17 / 100) +
      (t - 17 / 100) * (Real.log (1 - 17 / 100) - Real.log (17 / 100)) =
      Real.log 100 - Real.log 83 + t * (Real.log 83 - Real.log 17) := by
    norm_num [Real.binEntropy]
    rw [Real.log_div (by norm_num : (100 : ℝ) ≠ 0) (by norm_num : (17 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (100 : ℝ) ≠ 0) (by norm_num : (83 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (83 : ℝ) ≠ 0) (by norm_num : (100 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (17 : ℝ) ≠ 0) (by norm_num : (100 : ℝ) ≠ 0)]
    ring
  rw [heq] at htan
  unfold entropy tangentA tangentB
  have hdiv := div_le_div_of_nonneg_right htan log_two_pos.le
  apply le_of_le_of_eq hdiv
  ring

theorem phi_above_tangent {t : ℝ} (ht : 0 ≤ t) :
    phi tangentPoint + (t - tangentPoint) * phiDeriv tangentPoint ≤ phi t := by
  have hfact : phi t - (phi tangentPoint + (t - tangentPoint) * phiDeriv tangentPoint) =
      (t - tangentPoint) ^ 2 * (18 / 25 + (6 / 25) * (t + 2 * tangentPoint)) := by
    unfold phi phiDeriv
    ring
  have hnonneg : 0 ≤ (t - tangentPoint) ^ 2 *
      (18 / 25 + (6 / 25) * (t + 2 * tangentPoint)) := by
    apply mul_nonneg (sq_nonneg _)
    dsimp [tangentPoint]
    linarith
  linarith

/-- A single supporting line gives a uniform bound, including both endpoints. -/
theorem entropy_phi_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    entropy t < entropyRatio * (1 + phi t) := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hl := lt_trans tangentA_bound tangent_left_margin
  have hr := lt_trans tangentAB_bound tangent_right_margin
  have hline : tangentA + tangentB * t <
      entropyRatio * (1 + phi tangentPoint + (t - tangentPoint) * phiDeriv tangentPoint) := by
    by_cases hhalf : t < 1 / 2
    · have hp := mul_lt_mul_of_pos_left hl (by linarith : 0 < 1 - 2 * t)
      have hq := mul_le_mul_of_nonneg_left hr.le (by linarith [ht.1] : 0 ≤ 2 * t)
      nlinarith
    · have heq : t = 1 / 2 := by linarith [ht.2]
      rw [heq]
      simpa [div_eq_mul_inv] using hr
  have hpoly := mul_le_mul_of_nonneg_left (phi_above_tangent ht.1)
    (by norm_num [entropyRatio] : 0 ≤ entropyRatio)
  have hent := entropy_tangent ht1
  linarith

/-- The two nonnegative initial terms of the convergent logarithm series. -/
theorem neg_log_one_sub_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t + t ^ 2 / 2 ≤ -Real.log (1 - t) := by
  have habs : |t| < 1 := by rwa [abs_of_nonneg ht0]
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ => div_nonneg (pow_nonneg ht0 _) (by positivity)) hs
  norm_num [Finset.sum_range_succ] at h
  exact h

noncomputable def gammaNumerator (t : ℝ) : ℝ :=
  (1 - t) * Real.log (1 - t) + (255 + t) * Real.log (255 + t) - 255 * Real.log 255

theorem gamma_formula {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    gamma t = gammaNumerator t / Real.log 2 := by
  have h1 : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
  have h255 : (255 + t : ℝ) ≠ 0 := by linarith [ht.1]
  unfold gamma
  rw [entropy_eq, entropy_eq]
  rw [show 1 - (1 - t) / 256 = (255 + t) / 256 by ring]
  norm_num
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (256 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (255 : ℝ) ≠ 0) (by norm_num : (256 : ℝ) ≠ 0),
    Real.log_div h1 (by norm_num : (256 : ℝ) ≠ 0),
    Real.log_div h255 (by norm_num : (256 : ℝ) ≠ 0)]
  simp only [Real.log_one]
  unfold gammaNumerator
  ring

theorem hasDerivAt_phi (t : ℝ) : HasDerivAt phi (phiDeriv t) t := by
  have hd := (((hasDerivAt_id t).const_mul (799 / 100)).add
    (((hasDerivAt_id t).pow 2).const_mul (18 / 25))).add
      (((hasDerivAt_id t).pow 3).const_mul (6 / 25))
  change HasDerivAt phi _ t at hd
  apply hd.congr_deriv
  dsimp [phiDeriv]
  ring

theorem phi_increment_bound {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) (huv : u < v) :
    phi v - phi u < 9 * (v - u) := by
  apply (convex_Icc (0 : ℝ) (1 / 2)).image_sub_lt_mul_sub_of_deriv_lt
    (fun y _ => (hasDerivAt_phi y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_phi y).differentiableAt.differentiableWithinAt)
    (fun y hy => ?_) u hu v hv huv
  rw [(hasDerivAt_phi y).deriv]
  exact phi_derivative_lt_nine (interior_subset hy)

theorem phi_step_rounding {u v m K : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) (hv : v ∈ Icc (0 : ℝ) (1 / 2))
    (hm : 0 < m) (hstep : v - u = 1 / m) (hprev : phi u < K) :
    phi v < K + 9 / m := by
  have huv : u < v := by
    have : 0 < 1 / m := by positivity
    linarith
  have h := phi_increment_bound hu hv huv
  rw [hstep] at h
  rw [show 9 / m = 9 * (1 / m) by ring]
  linarith

theorem hasDerivAt_gammaNumerator {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt gammaNumerator (Real.log (255 + t) - Real.log (1 - t)) t := by
  have h1 : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
  have h255 : (255 + t : ℝ) ≠ 0 := by linarith [ht.1]
  have hd1 := (hasDerivAt_id t).const_sub 1
  have hd255 := (hasDerivAt_id t).const_add 255
  have hd := ((hd1.mul (hd1.log h1)).add (hd255.mul (hd255.log h255))).sub_const
    (255 * Real.log 255)
  change HasDerivAt gammaNumerator _ t at hd
  apply hd.congr_deriv
  dsimp only [id_eq]
  field_simp [h1, h255]
  <;> ring

theorem gamma_derivative_above_phi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.log 2 * phiDeriv t ≤ Real.log (255 + t) - Real.log (1 - t) := by
  have hlog : Real.log 255 ≤ Real.log (255 + t) :=
    Real.log_le_log (by norm_num) (by linarith [ht.1])
  have hneg := neg_log_one_sub_lower ht.1 (by linarith [ht.2])
  have hpoly : 0 ≤ (36 / 25 : ℝ) * t + (18 / 25) * t ^ 2 := by
    nlinarith [ht.1, sq_nonneg t]
  have hprod := mul_le_mul_of_nonneg_right log_two_upper.le hpoly
  dsimp [phiDeriv]
  nlinarith [log_255_lower]

/-- The cubic switch is valid for the entire interval used by every level. -/
theorem phi_le_gamma {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    phi t ≤ gamma t := by
  let F : ℝ → ℝ := fun y => gammaNumerator y - Real.log 2 * phi y
  let F' : ℝ → ℝ := fun y =>
    Real.log (255 + y) - Real.log (1 - y) - Real.log 2 * phiDeriv y
  have hd : ∀ y ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt F (F' y) y := by
    intro y hy
    exact (hasDerivAt_gammaNumerator hy).sub ((hasDerivAt_phi y).const_mul (Real.log 2))
  have hm : MonotoneOn F (Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 2))
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    exact sub_nonneg.mpr (gamma_derivative_above_phi (interior_subset hy))
  have hmono := hm (by constructor <;> norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) ht ht.1
  have hzero : F 0 = 0 := by norm_num [F, gammaNumerator, phi]
  rw [hzero] at hmono
  rw [gamma_formula ht, le_div_iff₀ log_two_pos]
  dsimp [F] at hmono
  nlinarith

/-- The rational threshold tested by the integer cubic switch. -/
def switchThreshold (a : ℝ) : ℝ := (boxSaving - 2 * bandShift + a) / (1 - a)

theorem switchThreshold_upper {a : ℝ} (ha : a ∈ Icc (0 : ℝ) terminalFraction) :
    switchThreshold a ≤ 941 / 350 := by
  have hden : 0 < 1 - a := by dsimp [terminalFraction] at ha; linarith [ha.2]
  rw [switchThreshold, div_le_iff₀ hden]
  dsimp [boxSaving, bandShift, terminalFraction] at *
  linarith [ha.2]

theorem switch_box_bound {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) terminalFraction)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hswitch : switchThreshold a ≤ phi t) :
    boxSaving ≤ 2 * bandShift - a + (1 - a) * gamma t := by
  have hden : 0 < 1 - a := by dsimp [terminalFraction] at ha; linarith [ha.2]
  have hs := (div_le_iff₀ hden).mp hswitch
  have hg := mul_le_mul_of_nonneg_left (phi_le_gamma ht) hden.le
  linarith

/-- The entropy charge including the exact `9/mu` integer-rounding allowance. -/
theorem switch_entropy_bound {a t mu : ℝ}
    (ha : a ∈ Icc (0 : ℝ) terminalFraction) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (hmu : 0 < mu)
    (hswitch : phi t < switchThreshold a + 9 / ((1 - a) * mu)) :
    (1 - a) * entropy t <
      entropyRatio * (1 + boxSaving - 2 * bandShift) + 9 * entropyRatio / mu := by
  have hden : 0 < 1 - a := by dsimp [terminalFraction] at ha; linarith [ha.2]
  have hr : 0 < entropyRatio := by norm_num [entropyRatio]
  have hh := mul_lt_mul_of_pos_left (entropy_phi_bound ht) hden
  have hp := mul_lt_mul_of_pos_left hswitch (mul_pos hden hr)
  have hid : (1 - a) * entropyRatio *
      (1 + (switchThreshold a + 9 / ((1 - a) * mu))) =
      entropyRatio * (1 + boxSaving - 2 * bandShift) + 9 * entropyRatio / mu := by
    unfold switchThreshold
    field_simp [ne_of_gt hden, ne_of_gt hmu]
    ring
  rw [← hid]
  nlinarith

theorem recursive_saving_value :
    1 / 2 - bandShift - kappaCap - entropyRatio * (1 + boxSaving - 2 * bandShift)
      = (190893 / 1000000 : ℝ) := by
  norm_num [bandShift, kappaCap, entropyRatio, boxSaving]

theorem recursive_exponent_value :
    2 - epsilon *
      (1 / 2 - bandShift - kappaCap - entropyRatio * (1 + boxSaving - 2 * bandShift))
      = certificateExponent := by
  norm_num [epsilon, bandShift, kappaCap, entropyRatio, boxSaving, certificateExponent]

theorem certificate_margin : targetExponent - certificateExponent = (893 / 5000000 : ℝ) := by
  norm_num [targetExponent, certificateExponent]

theorem certificate_lt_target : certificateExponent < targetExponent := by
  norm_num [certificateExponent, targetExponent]

/-! ## The real-valued ledger, before the algorithmic cost lemmas are applied -/

/-- The twelve charges in the proposed implementation, including reading the input. -/
def costLedger (e k h : ℝ) : List ℝ :=
  [2 * epsilon * e,
   1 + epsilon * (e - bandShift),
   2 - epsilon * boxSaving,
   2 - epsilon * (1 / 2 + bandShift - h),
   2 - epsilon * (1 / 2 - bandShift - k - entropyRatio * (1 + boxSaving - 2 * bandShift)),
   2 - epsilon * (terminalFraction - 1 / 2 - bandShift - k),
   epsilon * (8 / 5) * (e + 1 / 2),
   2 + epsilon * (4 / 5 - (2 / 5) * e - 2 * bandShift),
   1 + epsilon * (1 / 2 - bandShift),
   2 - epsilon * (e + bandShift),
   2 - 2 * epsilon * (e + bandShift),
   1]

/-- Uniform ledger bounds; the hypotheses must be supplied by the analytic certificate. -/
theorem cost_ledger_bounds {e k h : ℝ} (he0 : 4 < e) (he1 : e < 19 / 4)
    (hk : k < kappaCap) (hh : h < 1 / 4) :
    2 * epsilon * e < 19 / 10 ∧
    1 + epsilon * (e - bandShift) < 49 / 25 ∧
    2 - epsilon * boxSaving = 9809 / 5000 ∧
    2 - epsilon * (1 / 2 + bandShift - h) < 49 / 25 ∧
    2 - epsilon * (1 / 2 - bandShift - k - entropyRatio * (1 + boxSaving - 2 * bandShift))
      < certificateExponent ∧
    2 - epsilon * (terminalFraction - 1 / 2 - bandShift - k) < 19603 / 10000 ∧
    epsilon * (8 / 5) * (e + 1 / 2) < 42 / 25 ∧
    2 + epsilon * (4 / 5 - (2 / 5) * e - 2 * bandShift) < 93 / 50 ∧
    1 + epsilon * (1 / 2 - bandShift) = 111 / 100 ∧
    2 - epsilon * (e + bandShift) < 121 / 100 ∧
    2 - 2 * epsilon * (e + bandShift) < 21 / 50 ∧
    epsilon * (e + bandShift) < 1 := by
  dsimp [epsilon, bandShift, boxSaving, entropyRatio, terminalFraction,
    certificateExponent, kappaCap] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem all_ledger_caps_le_certificate :
    ∀ t ∈ ([19 / 10, 49 / 25, 9809 / 5000, 19603 / 10000,
      42 / 25, 93 / 50, 111 / 100, 121 / 100, 21 / 50, 1] : List ℝ),
      t ≤ certificateExponent := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [certificateExponent]

/-- The ledger instantiated with the entropy-defined parameters, with no analytic hypotheses. -/
theorem all_costs_le_certificate :
    ∀ t ∈ costLedger E kappa (entropy initialTheta), t ≤ certificateExponent := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    cost_ledger_bounds E_bounds.1 E_bounds.2 kappa_bound initial_entropy_bound
  intro t ht
  simp only [costLedger, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [certificateExponent] at * <;> linarith

/-- Each certified exponent is strictly smaller than `1.962`. -/
theorem all_costs_lt_target :
    ∀ t ∈ costLedger E kappa (entropy initialTheta), t < targetExponent := by
  intro t ht
  exact lt_of_le_of_lt (all_costs_le_certificate t ht) certificate_lt_target

end ThreeSum.Parameters
end

section
/-! unit: Submission.ThreeSum.BinomialEntropy (from Submission/Submission/ThreeSum/BinomialEntropy.lean) -/

/-!
# A finite entropy certificate for every binomial coefficient

The proof uses the mode of the exact binomial expansion with integral weights `k`
and `n-k`. It does not invoke Stirling's formula or introduce an asymptotic assumption.
-/

noncomputable section

namespace ThreeSum.BinomialEntropy

open Finset Real Set Filter
open scoped Topology

set_option maxRecDepth 10000

def weight (n k j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (k : ℝ) ^ j * ((n - k : ℕ) : ℝ) ^ (n - j)

theorem weight_nonneg (n k j : ℕ) : 0 ≤ weight n k j := by
  unfold weight
  positivity

theorem weight_recurrence {n k j : ℕ} (hj : j < n) :
    weight n k (j + 1) * ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) =
      weight n k j * ((n - j : ℕ) : ℝ) * (k : ℝ) := by
  have hc : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have hp : ((n - k : ℕ) : ℝ) ^ (n - j) =
      ((n - k : ℕ) : ℝ) ^ (n - (j + 1)) * ((n - k : ℕ) : ℝ) := by
    rw [show n - j = n - (j + 1) + 1 by omega, pow_succ]
  unfold weight
  rw [pow_succ, hp]
  calc
    _ = ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
        (k : ℝ) ^ j * ((n - k : ℕ) : ℝ) ^ (n - (j + 1)) * k * (n - k : ℕ) := by ring
    _ = ((n.choose j : ℝ) * ((n - j : ℕ) : ℝ)) *
        (k : ℝ) ^ j * ((n - k : ℕ) : ℝ) ^ (n - (j + 1)) * k * (n - k : ℕ) := by rw [hc]
    _ = _ := by ring

theorem weight_step_up {n k j : ℕ} (hk : k < n) (hj : j < k) :
    weight n k j ≤ weight n k (j + 1) := by
  have hrec := weight_recurrence (k := k) (lt_trans hj hk)
  have hsub : 0 < n - k := Nat.sub_pos_of_lt hk
  have hcpos : 0 < ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by positivity
  have hfactor : ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤
      ((n - j : ℕ) : ℝ) * (k : ℝ) := by
    rw [Nat.cast_sub hk.le, Nat.cast_sub (lt_trans hj hk).le, Nat.cast_add, Nat.cast_one]
    have hkj : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hkj)]
  have hmul := mul_le_mul_of_nonneg_left hfactor (weight_nonneg n k j)
  apply (mul_le_mul_iff_of_pos_right hcpos).mp
  nlinarith

theorem weight_step_down {n k j : ℕ} (hk : k < n) (hj : k ≤ j) :
    weight n k (j + 1) ≤ weight n k j := by
  by_cases hjn : j < n
  · have hrec := weight_recurrence (k := k) hjn
    have hsub : 0 < n - k := Nat.sub_pos_of_lt hk
    have hcpos : 0 < ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by positivity
    have hfactor : ((n - j : ℕ) : ℝ) * (k : ℝ) ≤
        ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk.le, Nat.cast_sub hjn.le, Nat.cast_add, Nat.cast_one]
      have hkj : (k : ℝ) ≤ j := by exact_mod_cast hj
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      have hn : 0 ≤ (n : ℝ) := by positivity
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hkj)]
    have hmul := mul_le_mul_of_nonneg_left hfactor (weight_nonneg n k j)
    apply (mul_le_mul_iff_of_pos_right hcpos).mp
    nlinarith
  · have hz : weight n k (j + 1) = 0 := by
      simp [weight, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
    rw [hz]
    exact weight_nonneg n k j

theorem weight_mode {n k j : ℕ} (hk : k < n) : weight n k j ≤ weight n k k := by
  by_cases hj : j ≤ k
  · have hu : ∀ {a b : ℕ}, a ≤ b → b ≤ k → weight n k a ≤ weight n k b := by
      intro a b hab
      induction hab with
      | refl => intro _; exact le_rfl
      | @step b hab ih =>
          intro hbk
          exact (ih (by omega)).trans (weight_step_up hk (by omega))
    exact hu hj le_rfl
  · have hd : AntitoneOn (weight n k) {i | k ≤ i} :=
      antitoneOn_nat_Ici_of_succ_le (fun i hi => weight_step_down hk hi)
    have hkj : k ≤ j := by omega
    exact hd (a := k) (by simp) (b := j) hkj hkj

theorem sum_weight {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ range (n + 1), weight n k j = (n : ℝ) ^ n := by
  have h := add_pow (k : ℝ) ((n - k : ℕ) : ℝ) n
  rw [← Nat.cast_add, Nat.add_sub_of_le hk] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  unfold weight
  ring

theorem weight_bounds {n k : ℕ} (hk : k < n) :
    weight n k k ≤ (n : ℝ) ^ n ∧
      (n : ℝ) ^ n ≤ (n + 1 : ℝ) * weight n k k := by
  constructor
  · rw [← sum_weight hk.le]
    exact single_le_sum (fun j _ => weight_nonneg n k j) (mem_range.mpr (by omega))
  · rw [← sum_weight hk.le]
    calc
      _ ≤ ∑ _j ∈ range (n + 1), weight n k k := sum_le_sum (fun _ _ => weight_mode hk)
      _ = _ := by simp

theorem weight_positive {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    0 < weight n k k := by
  have hc : 0 < n.choose k := Nat.choose_pos hk.le
  have hsub : 0 < n - k := Nat.sub_pos_of_lt hk
  unfold weight
  positivity

theorem log_weight {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    Real.log (weight n k k) = Real.log (n.choose k : ℝ) +
      (k : ℝ) * Real.log k + ((n - k : ℕ) : ℝ) * Real.log (n - k : ℕ) := by
  have hc : 0 < n.choose k := Nat.choose_pos hk.le
  have hsub : 0 < n - k := Nat.sub_pos_of_lt hk
  unfold weight
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

theorem entropy_numerator {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    (n : ℝ) * Real.binEntropy ((k : ℝ) / n) = (n : ℝ) * Real.log n -
      (k : ℝ) * Real.log k - ((n - k : ℕ) : ℝ) * Real.log (n - k : ℕ) := by
  have hn : (n : ℝ) ≠ 0 := by have : 0 < n := lt_trans hk0 hk; positivity
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hsub : 0 < n - k := Nat.sub_pos_of_lt hk
  have hsub' : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
  have hcomp : (1 : ℝ) - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk.le]
    field_simp
  unfold Real.binEntropy
  simp only [Real.log_inv]
  rw [hcomp, Real.log_div hk' hn, Real.log_div hsub' hn]
  rw [Nat.cast_sub hk.le]
  field_simp
  ring

theorem log_choose_entropy_bounds_interior {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    (n : ℝ) * Real.binEntropy ((k : ℝ) / n) - Real.log (n + 1 : ℝ) ≤
        Real.log (n.choose k : ℝ) ∧
      Real.log (n.choose k : ℝ) ≤ (n : ℝ) * Real.binEntropy ((k : ℝ) / n) := by
  have hn : 0 < n := lt_trans hk0 hk
  have hw := weight_bounds hk
  have hup := Real.log_le_log (weight_positive hk0 hk) hw.1
  have hlo := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ n) hw.2
  rw [Real.log_pow, log_weight hk0 hk] at hup
  rw [Real.log_pow, Real.log_mul (by positivity : (n + 1 : ℝ) ≠ 0)
    (weight_positive hk0 hk).ne', log_weight hk0 hk] at hlo
  rw [entropy_numerator hk0 hk]
  constructor <;> linarith

/-- Finite entropy bounds, including zero and full layers. -/
theorem log_choose_entropy_bounds {n k : ℕ} (hk : k ≤ n) :
    (n : ℝ) * Real.binEntropy ((k : ℝ) / n) - Real.log (n + 1 : ℝ) ≤
        Real.log (n.choose k : ℝ) ∧
      Real.log (n.choose k : ℝ) ≤ (n : ℝ) * Real.binEntropy ((k : ℝ) / n) := by
  have hl : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  by_cases hk0 : k = 0
  · subst k
    simp only [Nat.choose_zero_right, Nat.cast_zero, zero_div, Real.binEntropy_zero,
      mul_zero, Nat.cast_one, Real.log_one, zero_sub]
    exact ⟨by linarith, le_rfl⟩
  by_cases hkn : k = n
  · subst k
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hk0
    simp only [Nat.choose_self, div_self hn, Real.binEntropy_one, mul_zero,
      Nat.cast_one, Real.log_one, zero_sub]
    exact ⟨by linarith, le_rfl⟩
  exact log_choose_entropy_bounds_interior (Nat.pos_of_ne_zero hk0) (lt_of_le_of_ne hk hkn)

/-- Exact finite error on an integer multiple of a rational-proportion layer. -/
theorem fixed_ratio_bounds {c r m : ℕ} (hc : 0 < c) (hr : r ≤ c) (hm : 0 < m) :
    (c : ℝ) * Real.binEntropy ((r : ℝ) / c) - Real.log (c * m + 1 : ℝ) / m ≤
        Real.log ((c * m).choose (r * m) : ℝ) / m ∧
      Real.log ((c * m).choose (r * m) : ℝ) / m ≤
        (c : ℝ) * Real.binEntropy ((r : ℝ) / c) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h := log_choose_entropy_bounds (Nat.mul_le_mul_right m hr)
  have hp : (((r * m : ℕ) : ℝ) / ((c * m : ℕ) : ℝ)) = (r : ℝ) / c := by
    push_cast
    field_simp
  rw [hp, Nat.cast_mul] at h
  constructor
  · apply (le_div_iff₀ hm').mpr
    have heq : ((c : ℝ) * Real.binEntropy ((r : ℝ) / c) -
        Real.log (c * m + 1 : ℝ) / m) * m =
        (c : ℝ) * m * Real.binEntropy ((r : ℝ) / c) - Real.log (c * m + 1 : ℝ) := by
      field_simp
    rw [heq]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h.1
  · apply (div_le_iff₀ hm').mpr
    nlinarith [h.2]

theorem logarithmic_error_tendsto_zero {c : ℕ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => Real.log (c * m + 1 : ℝ) / m) atTop (𝓝 0) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun m : ℕ => (c : ℝ) * m + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (hn.const_mul_atTop hc')
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp harg
  have hi := hn.inv_tendsto_atTop
  have hprod := hl.mul ((tendsto_const_nhds (x := (c : ℝ))).add hi)
  have heq : (fun m : ℕ => Real.log (c * m + 1 : ℝ) / m) =ᶠ[atTop]
      (fun m : ℕ => (Real.log (c * m + 1 : ℝ) / (c * m + 1)) * ((c : ℝ) + (m : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 1) hm)
    field_simp
  apply Tendsto.congr' heq.symm
  simpa only [Function.comp_apply, id_eq, zero_mul, Pi.inv_apply] using hprod

/-- The entropy rate follows from the explicit logarithmic finite error. -/
theorem fixed_ratio_tendsto {c r : ℕ} (hc : 0 < c) (hr : r ≤ c) :
    Tendsto (fun m : ℕ => Real.log ((c * m).choose (r * m) : ℝ) / m) atTop
      (𝓝 ((c : ℝ) * Real.binEntropy ((r : ℝ) / c))) := by
  have herr := logarithmic_error_tendsto_zero hc
  have hlo := (tendsto_const_nhds (x := (c : ℝ) * Real.binEntropy ((r : ℝ) / c))).sub herr
  have hbounds : ∀ᶠ m : ℕ in atTop,
      (c : ℝ) * Real.binEntropy ((r : ℝ) / c) - Real.log (c * m + 1 : ℝ) / m ≤
          Real.log ((c * m).choose (r * m) : ℝ) / m ∧
        Real.log ((c * m).choose (r * m) : ℝ) / m ≤
          (c : ℝ) * Real.binEntropy ((r : ℝ) / c) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact fixed_ratio_bounds hc hr (by omega)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hlo) tendsto_const_nhds (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

theorem fixed_ratio_bits_tendsto {c r : ℕ} (hc : 0 < c) (hr : r ≤ c) :
    Tendsto (fun m : ℕ => Real.log ((c * m).choose (r * m) : ℝ) / ((m : ℝ) * Real.log 2))
      atTop (𝓝 ((c : ℝ) * ThreeSum.Parameters.entropy ((r : ℝ) / c))) := by
  have h := (fixed_ratio_tendsto hc hr).div_const (Real.log 2)
  simpa [div_div, ThreeSum.Parameters.entropy, mul_div_assoc] using h

/-- The actual local output count has exponent `2 E` relative to `D=2^mu`. -/
theorem output_table_rate :
    Tendsto (fun m : ℕ => Real.log ((256 * m).choose m : ℝ) / ((m : ℝ) * Real.log 2))
      atTop (𝓝 (2 * ThreeSum.Parameters.E)) := by
  have h := fixed_ratio_bits_tendsto (c := 256) (r := 1) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num [ThreeSum.Parameters.E] <;> ring

/-- The actual local vertex count, with `mu=2h`, has the multiplicity rate used by the cover. -/
theorem vertex_table_rate :
    Tendsto (fun h : ℕ => Real.log ((512 * h).choose h : ℝ) / ((2 * h : ℝ) * Real.log 2))
      atTop (𝓝 (ThreeSum.Parameters.E + 1 / 2 + ThreeSum.Parameters.kappa / 2)) := by
  have h := (fixed_ratio_bits_tendsto (c := 512) (r := 1) (by norm_num) (by norm_num)).div_const 2
  convert h using 1
  · funext m
    simp only [Nat.one_mul, div_div]
    congr 1
    ring
  · norm_num [ThreeSum.Parameters.E, ThreeSum.Parameters.kappa]
    ring

/-- The maximum degree layer of the balanced microblock graph. -/
theorem degree_table_rate :
    Tendsto (fun h : ℕ => Real.log ((511 * h).choose h : ℝ) / ((2 * h : ℝ) * Real.log 2))
      atTop (𝓝 ((511 / 2 : ℝ) * ThreeSum.Parameters.entropy (1 / 511))) := by
  have h := (fixed_ratio_bits_tendsto (c := 511) (r := 1) (by norm_num) (by norm_num)).div_const 2
  convert h using 1
  · funext m
    simp only [Nat.one_mul, div_div]
    congr 1
    ring
  · norm_num
    ring

end ThreeSum.BinomialEntropy
end

section
/-! unit: Submission.ThreeSum.Asymptotics (from Submission/Submission/ThreeSum/Asymptotics.lean) -/

/-!
# Absorbing the explicit subpolynomial overhead budget

`Parameters` proves the real exponent ledger. This file proves the analytic absorption
step, including an explicit overhead envelope whose four terms account for:

* exhaustive local work on blocks of size proportional to `(log n)^(1/3)`;
* prime-window enumeration on the `exp(O(sqrt(log n)))` scale;
* polynomial local factors raised to `O(log n / (log n)^(1/3))` schedules;
* fixed constants and ordinary polylogarithmic factors.

This file does **not** assert that the algorithm has the stated envelope without a proof.
Its final runtime lemmas explicitly require the eventual upper bound on the actual cost.
Deriving that bound from the deterministic routines, their word sizes, all loop counts,
the integer-rounded block schedule and prime construction remains an algorithmic obligation.
-/

noncomputable section

namespace ThreeSum.Asymptotics

open Filter Real _root_.Asymptotics
open ThreeSum.Parameters
open scoped Topology

set_option maxRecDepth 10000

/-- An explicit vanishing exponent that covers all four overhead scales above. -/
def overheadExponent (C : ℝ) (n : ℕ) : ℝ :=
  C * ((Real.log n) ^ (-(1 / 3 : ℝ)) +
    (Real.log n) ^ (-(1 / 2 : ℝ)) +
    Real.log (Real.log n) / (Real.log n) ^ (1 / 3 : ℝ) +
    (Real.log n)⁻¹)

/-- The overhead budget itself, written as a power to retain exact real semantics. -/
def overheadEnvelope (C : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ overheadExponent C n

theorem log_nat_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem overheadExponent_tendsto_zero (C : ℝ) :
    Tendsto (overheadExponent C) atTop (𝓝 0) := by
  unfold overheadExponent
  have hthird := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    log_nat_tendsto_atTop
  have hhalf := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    log_nat_tendsto_atTop
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero.comp
    log_nat_tendsto_atTop
  have hinv := log_nat_tendsto_atTop.inv_tendsto_atTop
  simpa [Function.comp_def] using
    (hthird.add hhalf |>.add hlog |>.add hinv).const_mul C

/-- Any fixed positive exponent allowance eventually dominates the whole envelope. -/
theorem overheadEnvelope_eventually_le {C d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, overheadEnvelope C n ≤ (n : ℝ) ^ d := by
  have ho := (overheadExponent_tendsto_zero C).eventually (gt_mem_nhds hd)
  filter_upwards [ho, eventually_ge_atTop (1 : ℕ)] with n hn hge
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hge) hn.le

/-- Generic absorption. Its cost hypothesis is explicit, and is not supplied by arithmetic. -/
theorem natCost_isBigO_of_vanishing_exponent {T : ℕ → ℕ} {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 0))
    (hcost : ∀ᶠ n : ℕ in atTop,
      (T n : ℝ) ≤ (n : ℝ) ^ (certificateExponent + w n)) :
    (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ targetExponent) := by
  have hgap : 0 < targetExponent - certificateExponent := sub_pos.mpr certificate_lt_target
  have hwsmall := hw.eventually (gt_mem_nhds hgap)
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [hcost, hwsmall, eventually_ge_atTop (1 : ℕ)] with n hc hw hn
  have hle : (T n : ℝ) ≤ (n : ℝ) ^ targetExponent :=
    hc.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (T n : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ targetExponent)] using hle

/-- The same bridge with the explicit, separately proved overhead scale. -/
theorem natCost_isBigO_of_explicit_envelope {T : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ n : ℕ in atTop,
      (T n : ℝ) ≤ (n : ℝ) ^ certificateExponent * overheadEnvelope C n) :
    (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ targetExponent) := by
  apply natCost_isBigO_of_vanishing_exponent (overheadExponent_tendsto_zero C)
  filter_upwards [hcost, eventually_ge_atTop (1 : ℕ)] with n hc hn
  rw [overheadEnvelope, ← Real.rpow_add (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 1) hn))] at hc
  exact hc

end ThreeSum.Asymptotics
end

section
/-! unit: Submission.ThreeSum.PrimeDensity (from Submission/Submission/ThreeSum/PrimeDensity.lean) -/

/-!
# A proved supply of candidates for the deterministic modulus chain

The candidate interval is `(y, 4*y]`, a subset of `[y, 4*y]`. This is an explicit
revision from the preliminary `[y,2*y]` interval: Mathlib's elementary Chebyshev
constants give a positive difference on the fourfold interval. Multiplying the
window width by this fixed constant changes none of the target exponents.

The final theorem proves a concrete lower bound `y / (4 log y)` on the cardinality,
for every sufficiently large integer `y`. The set is an explicitly computable finset.
-/

namespace ThreeSum.PrimeDensity

open Real Filter Finset
open scoped Topology

def candidates (y : ℕ) : Finset ℕ := Nat.primesLE (4 * y) \ Nat.primesLE y

noncomputable section

theorem mem_candidates {p y : ℕ} :
    p ∈ candidates y ↔ Nat.Prime p ∧ y < p ∧ p ≤ 4 * y := by
  unfold candidates
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp4, hp⟩, hn⟩
    refine ⟨hp, ?_, hp4⟩
    by_contra h
    exact hn ⟨by omega, hp⟩
  · rintro ⟨hp, hyp, hp4⟩
    exact ⟨⟨hp4, hp⟩, fun h => (not_le_of_gt hyp) h.1⟩

theorem candidate_card_add (y : ℕ) :
    (candidates y).card + Nat.primeCounting y = Nat.primeCounting (4 * y) := by
  have hsub : Nat.primesLE y ⊆ Nat.primesLE (4 * y) := Nat.primesLE_mono (by omega)
  simpa only [candidates, Nat.primesLE_card_eq_primeCounting] using card_sdiff_add_card_eq_card hsub

def lowerScaled (y : ℕ) : ℝ :=
  (4 * Real.log 2 - Real.log (4 * y + 1 : ℝ) / y) /
    (1 + Real.log 4 / Real.log y)

theorem lowerScaled_tendsto : Tendsto lowerScaled atTop (𝓝 (4 * Real.log 2)) := by
  have herr := ThreeSum.BinomialEntropy.logarithmic_error_tendsto_zero (c := 4) (by norm_num)
  have hinv := ThreeSum.Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop
  have hnum := (tendsto_const_nhds (x := 4 * Real.log 2)).sub herr
  have hsmall := hinv.const_mul (Real.log 4)
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
  have h := hnum.div hden (by norm_num : (1 + Real.log 4 * 0 : ℝ) ≠ 0)
  unfold lowerScaled
  simpa [Pi.div_def, Pi.mul_def, div_eq_mul_inv, Pi.inv_apply] using h

theorem lowerScaled_identity {y : ℕ} (hy : 1 < y) :
    lowerScaled y * ((y : ℝ) / Real.log y) =
      ((4 * y : ℝ) * Real.log 2 - Real.log (4 * y + 1 : ℝ)) / Real.log (4 * y : ℝ) := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (lt_trans Nat.zero_lt_one hy)
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have hlog4y : Real.log (4 * y : ℝ) = Real.log 4 + Real.log y :=
    Real.log_mul (by norm_num) hy0.ne'
  have hsum : Real.log 4 + Real.log y ≠ 0 := by
    have h4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    linarith
  unfold lowerScaled
  rw [hlog4y]
  field_simp
  ring

theorem eventually_lower_count :
    ∀ᶠ y : ℕ in atTop, (2 : ℝ) * ((y : ℝ) / Real.log y) ≤ Nat.primeCounting (4 * y) := by
  have htwo : (2 : ℝ) < 4 * Real.log 2 := by linarith [ThreeSum.Parameters.log_two_lower]
  have hs := lowerScaled_tendsto.eventually (lt_mem_nhds htwo)
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with y hs hy
  have hy1 : 1 < y := by omega
  have hratio : 0 ≤ (y : ℝ) / Real.log y := by
    apply div_nonneg (Nat.cast_nonneg y)
    exact (Real.log_pos (by exact_mod_cast hy1)).le
  have hmul := mul_le_mul_of_nonneg_right hs.le hratio
  rw [lowerScaled_identity hy1] at hmul
  have hpi := Chebyshev.pi_ge (4 * y)
  push_cast at hpi
  exact hmul.trans hpi

theorem eventually_upper_count :
    ∀ᶠ y : ℕ in atTop, (Nat.primeCounting y : ℝ) ≤ (7 / 4 : ℝ) * ((y : ℝ) / Real.log y) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := (1 / 4 : ℝ)) (by norm_num))
  have hcoef : Real.log 4 + (1 / 4 : ℝ) < 7 / 4 := by
    have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [ThreeSum.Parameters.log_two_upper]
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with y hy hge
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hratio : 0 ≤ (y : ℝ) / Real.log y :=
    div_nonneg (Nat.cast_nonneg y) (Real.log_pos hy1).le
  have hbound : (Nat.primeCounting y : ℝ) ≤
      (Real.log 4 + 1 / 4) * ((y : ℝ) / Real.log y) := by simpa only [Nat.floor_natCast, mul_div_assoc] using hy
  exact hbound.trans (mul_le_mul_of_nonneg_right hcoef.le hratio)

/-- A concrete elementary density theorem for the executable candidate finset. -/
theorem eventually_candidate_density :
    ∀ᶠ y : ℕ in atTop, (y : ℝ) / (4 * Real.log y) ≤ ((candidates y).card : ℝ) := by
  filter_upwards [eventually_lower_count, eventually_upper_count] with y hlo hhi
  have hcard : ((candidates y).card : ℝ) + (Nat.primeCounting y : ℝ) =
      (Nat.primeCounting (4 * y) : ℝ) := by exact_mod_cast candidate_card_add y
  have hid : (y : ℝ) / (4 * Real.log y) = (1 / 4 : ℝ) * ((y : ℝ) / Real.log y) := by ring
  rw [hid]
  linarith

theorem eventually_candidates_nonempty :
    ∀ᶠ y : ℕ in atTop, (candidates y).Nonempty := by
  filter_upwards [eventually_candidate_density, eventually_ge_atTop (2 : ℕ)] with y hy hge
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hpos : (0 : ℝ) < (y : ℝ) / (4 * Real.log y) := by
    apply div_pos (by linarith)
    exact mul_pos (by norm_num) (Real.log_pos hy1)
  apply card_pos.mp
  exact_mod_cast lt_of_lt_of_le hpos hy

end

end ThreeSum.PrimeDensity
end


