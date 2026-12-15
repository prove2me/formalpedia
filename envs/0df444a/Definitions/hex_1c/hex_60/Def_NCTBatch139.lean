-- Prove2me | Definitions.hex_1c.hex_60.Def_NCTBatch139
-- name    : NCTBatch139
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:29:38.882668+00:00
-- url     : https://prove2.me/theorems/1c60da00-15c8-5ecb-9414-59cda03f9616
-- title:
--   Deterministic seeds for constructing finite fields
-- statement:
--   Cyclotomic polynomials provide the starting data for extensions of odd prime-power degree. A bounded lifting routine constructs the required auxiliary roots.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/BinaryNonresidueCorrectness.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.BinaryCyclotomicSeed, MIPRE.Foundations.LowDegree.BinaryQuotientPolynomial, MIPRE.Foundations.LowDegree.BinarySubstitution, MIPRE.Foundations.LowDegree.BinaryFactorizationCanonical, MIPRE.Foundations.LowDegree.BinaryArtinSchreierTower.

import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.KummerExtension
import Definitions.hex_34.hex_d3.Def_NCTBatch117
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_15.hex_2e.Def_NCTBatch080
import Definitions.hex_5e.hex_39.Def_NCTBatch039

/- MIPRE.Foundations.LowDegree.BinaryCyclotomicSeed -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# The deterministic cyclotomic seed for odd prime-power construction

For an odd prime `q`, factor `1+X+...+X^(q-1)` and choose the first factor in the
specified factorization order. This gives a concrete irreducible polynomial of
degree equal to the order of two modulo `q`; it does not enumerate fields.
-/

noncomputable section

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

/-- The all-one coefficient vector is the geometric-sum polynomial. -/
theorem polyOfBits_replicate_true (n : ℕ) :
    polyOfBits (List.replicate n true) = ∑ i ∈ Finset.range n, (X : Polynomial (ZMod 2)) ^ i := by
  unfold polyOfBits
  simp only [List.length_replicate]
  apply Finset.sum_congr rfl
  intro i hi
  have hl : i < n := Finset.mem_range.mp hi
  simp [List.getD_eq_getElem?_getD, hl, monomial_one_right_eq_X_pow]

/-- Lower coefficients of the prime cyclotomic polynomial; the leading one is implicit. -/
def cyclotomicLowerBits (u : Unary) : BitStr := List.replicate (u.length - 1) true

/-- Uniform unary printing of the binary prime-cyclotomic coefficient vector. -/
def cyclotomicLowerBitsProg : PolyTimeFun Unary BitStr :=
  congr (replicate.comp (PolyTimeFun.tail.pair (const true))) cyclotomicLowerBits (by
    intro u
    simp [cyclotomicLowerBits])

@[simp] theorem cyclotomicLowerBitsProg_apply (u : Unary) :
    cyclotomicLowerBitsProg u = cyclotomicLowerBits u := rfl

/-- The printed monic polynomial is exactly the cyclotomic polynomial at every prime. -/
theorem polyOfBits_cyclotomicLowerBits (q : ℕ) (hq : q.Prime) :
    polyOfBits (cyclotomicLowerBits (unary q) ++ [true]) = cyclotomic q (ZMod 2) := by
  let : Fact q.Prime := ⟨hq⟩
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  rw [cyclotomicLowerBits, length_unary, ← List.replicate_one, ← List.replicate_add, hq1,
    polyOfBits_replicate_true, cyclotomic_prime]

/-- Choose the first factor in the fixed deterministic factorization order. -/
def cyclotomicSeedBits (u : Unary) : BitStr :=
  (BinaryQuotient.factorBitsProg (cyclotomicLowerBits u)).headD []

/-- One fixed ambient program producing the auxiliary irreducible seed. -/
def cyclotomicSeedBitsProg : PolyTimeFun Unary BitStr :=
  (PolyTimeFun.headD []).comp (BinaryQuotient.factorBitsProg.comp cyclotomicLowerBitsProg)

@[simp] theorem cyclotomicSeedBitsProg_apply (u : Unary) :
    cyclotomicSeedBitsProg u = cyclotomicSeedBits u := rfl

/-- An odd prime remains nonzero in the binary field. -/
theorem oddPrime_cast_ne_zero (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : (q : ZMod 2) ≠ 0 := by
  intro hz
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop) ((CharP.cast_eq_zero_iff (ZMod 2) 2 q).mp hz)

/-- The chosen seed is a specified monic irreducible divisor of the prime cyclotomic polynomial. -/
theorem cyclotomicSeedBits_correct (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (polyOfBits (cyclotomicSeedBits (unary q))).Monic ∧
    Irreducible (polyOfBits (cyclotomicSeedBits (unary q))) ∧
    polyOfBits (cyclotomicSeedBits (unary q)) ∣ cyclotomic q (ZMod 2) := by
  let p := cyclotomicLowerBits (unary q)
  have hp : p.length = (cyclotomic q (ZMod 2)).natDegree := by
    rw [← polyOfBits_cyclotomicLowerBits q hq, natDegree_polyOfBits_append_true]
  have hp0 : p ≠ [] := by
    intro h
    have he := congrArg List.length h
    simp only [p, cyclotomicLowerBits, length_unary, List.length_replicate, List.length_nil] at he
    have := hq.two_le
    omega
  let : NeZero (q : ZMod 2) := ⟨oddPrime_cast_ne_zero q hq hq2⟩
  have hs := squarefree_cyclotomic q (ZMod 2)
  have hprod := BinaryQuotient.factorBitsProg_prod (cyclotomic q (ZMod 2))
    (cyclotomic.monic q (ZMod 2)) p hp (polyOfBits_cyclotomicLowerBits q hq).symm hp0 hs
  have hnonempty : BinaryQuotient.factorBitsProg p ≠ [] := by
    intro hz
    rw [hz, List.map_nil, List.prod_nil] at hprod
    have hd := congrArg Polynomial.natDegree hprod
    rw [← hp] at hd
    simp only [natDegree_one] at hd
    exact hp0 (List.length_eq_zero_iff.mp hd.symm)
  have hmem : cyclotomicSeedBits (unary q) ∈ BinaryQuotient.factorBitsProg p := by
    change (BinaryQuotient.factorBitsProg p).headD [] ∈ _
    cases hl : BinaryQuotient.factorBitsProg p with
    | nil => exact (hnonempty hl).elim
    | cons a l => simp
  have hfac := BinaryQuotient.factorBitsProg_factors (cyclotomic q (ZMod 2))
    (cyclotomic.monic q (ZMod 2)) p hp (polyOfBits_cyclotomicLowerBits q hq).symm hp0 hs _ hmem
  refine ⟨hfac.1, hfac.2, ?_⟩
  rw [← hprod]
  exact List.dvd_prod (List.mem_map.mpr ⟨_, hmem, rfl⟩)

/-- The seed degree is the multiplicative order of two modulo the odd prime. -/
theorem cyclotomicSeedBits_natDegree (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hcop : Nat.Coprime 2 q) :
    (polyOfBits (cyclotomicSeedBits (unary q))).natDegree =
      orderOf (ZMod.unitOfCoprime (2 ^ 1) (hcop.pow_left 1)) := by
  have h := cyclotomicSeedBits_correct q hq hq2
  exact natDegree_of_dvd_cyclotomic_of_irreducible
    (show Fintype.card (ZMod 2) = 2 ^ 1 by simp) hcop h.2.2 h.2.1

/-- The seed has positive degree dividing `q-1`, so its size is polynomial in unary `q`. -/
theorem cyclotomicSeedBits_degree_dvd (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    0 < (polyOfBits (cyclotomicSeedBits (unary q))).natDegree ∧
      (polyOfBits (cyclotomicSeedBits (unary q))).natDegree ∣ q - 1 := by
  have h := cyclotomicSeedBits_correct q hq hq2
  refine ⟨h.2.1.natDegree_pos, ?_⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  let : NeZero q := ⟨hq.ne_zero⟩
  rw [cyclotomicSeedBits_natDegree q hq hq2 hcop]
  have hd := orderOf_dvd_card (x := ZMod.unitOfCoprime (2 ^ 1) (hcop.pow_left 1))
  simpa only [ZMod.card_units_eq_totient, Nat.totient_prime hq] using hd

/-- The seed degree is coprime to the requested odd prime. -/
theorem cyclotomicSeedBits_degree_coprime (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    Nat.Coprime (polyOfBits (cyclotomicSeedBits (unary q))).natDegree q := by
  have h := (cyclotomicSeedBits_degree_dvd q hq hq2).2
  have hc : Nat.Coprime (q - 1) q := by
    have hc : Nat.Coprime (q - 1) ((q - 1) + 1) := by simp
    simpa only [Nat.sub_add_cancel hq.one_le] using hc
  exact hc.of_dvd_left h

end MIPRE.LowDegree.BinaryPolynomial

end

end

/- MIPRE.Foundations.LowDegree.BinaryQuotientPolynomial -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Polynomial arithmetic with supplied binary-quotient coefficient vectors -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun BinaryPolynomial Polynomial

/-- Add coefficient lists, keeping unmatched final coefficients. -/
def addCoeffLists : List BitStr → List BitStr → List BitStr
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => xorBits a b :: addCoeffLists as bs

@[simp] theorem addCoeffLists_nil_right (as : List BitStr) : addCoeffLists as [] = as := by
  cases as <;> rfl

@[simp] theorem length_addCoeffLists (as bs : List BitStr) :
    (addCoeffLists as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [addCoeffLists]
  | cons a as ih =>
    cases bs <;> simp [addCoeffLists, ih, Nat.succ_max_succ]

/-- Addition keeps all correctly sized coefficients correctly sized. -/
theorem addCoeffLists_width (as bs : List BitStr) (n : ℕ)
    (ha : ∀ a ∈ as, a.length = n) (hb : ∀ b ∈ bs, b.length = n) :
    ∀ c ∈ addCoeffLists as bs, c.length = n := by
  induction as generalizing bs with
  | nil => exact hb
  | cons a as ih =>
    cases bs with
    | nil => exact ha
    | cons b bs =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp [ha a (by simp), hb b (by simp)]
      · exact ih bs (fun d hd => ha d (by simp [hd])) (fun d hd => hb d (by simp [hd])) c hc

/-- Addition cannot exceed a common bound on the input coefficient widths. -/
theorem addCoeffLists_width_le (as bs : List BitStr) (n : ℕ)
    (ha : ∀ a ∈ as, a.length ≤ n) (hb : ∀ b ∈ bs, b.length ≤ n) :
    ∀ c ∈ addCoeffLists as bs, c.length ≤ n := by
  induction as generalizing bs with
  | nil => exact hb
  | cons a as ih =>
    cases bs with
    | nil => exact ha
    | cons b bs =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (by rw [length_xorBits]; exact (min_le_left _ _).trans (ha a (by simp)))
      · exact ih bs (fun d hd => ha d (by simp [hd])) (fun d hd => hb d (by simp [hd])) c hc

variable {R : Type*} [CommRing R]

/-- Coefficient-list addition implements addition of the interpreted polynomials. -/
theorem coeffPolynomial_addCoeffLists [CharP R 2] (z : R) (as bs : List BitStr) (n : ℕ)
    (ha : ∀ a ∈ as, a.length = n) (hb : ∀ b ∈ bs, b.length = n) :
    coeffPolynomial z (addCoeffLists as bs) = coeffPolynomial z as + coeffPolynomial z bs := by
  induction as generalizing bs with
  | nil => simp [addCoeffLists]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffLists]
    | cons b bs =>
      rw [addCoeffLists, coeffPolynomial_cons,
        evalBits_xor z a b ((ha a (by simp)).trans (hb b (by simp)).symm),
        ih bs (fun d hd => ha d (by simp [hd])) (fun d hd => hb d (by simp [hd]))]
      simp only [coeffPolynomial_cons, map_add]
      ring

abbrev AddState := List BitStr × List BitStr

def addStep (s : AddState) (a : BitStr) : AddState :=
  match s.1 with
  | [] => ([], a :: s.2)
  | b :: bs => (bs, xorBits a b :: s.2)

def finishAdd (s : AddState) : List BitStr := s.2.reverse ++ s.1

theorem finishAdd_fold (as bs acc : List BitStr) :
    finishAdd (as.foldl addStep (bs, acc)) = acc.reverse ++ addCoeffLists as bs := by
  induction as generalizing bs acc with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil =>
      rw [List.foldl_cons]
      change finishAdd (as.foldl addStep ([], a :: acc)) = _
      rw [ih]
      simp [addCoeffLists, List.append_assoc]
    | cons b bs =>
      rw [List.foldl_cons]
      change finishAdd (as.foldl addStep (bs, xorBits a b :: acc)) = _
      rw [ih]
      simp [addCoeffLists, List.append_assoc]

def addStepProg : PolyTimeFun (AddState × BitStr) AddState :=
  let nilCase : PolyTimeFun (AddState × BitStr) AddState :=
    (const []).pair (cons snd (snd.comp fst))
  let consCase : PolyTimeFun ((AddState × BitStr) × (BitStr × List BitStr)) AddState :=
    (snd.comp snd).pair
      (cons (xorBitsProg.comp ((snd.comp fst).pair (fst.comp snd)))
        (snd.comp (fst.comp fst)))
  (casesList nilCase consCase).comp ((PolyTimeFun.id _).pair (fst.comp fst))

theorem addStepProg_apply (s : AddState) (a : BitStr) :
    addStepProg (s, a) = addStep s a := by
  rcases s with ⟨bs, acc⟩
  cases bs <;> rfl

theorem addStep_growth (s : AddState) (a : BitStr) :
    esize (addStepProg (s, a)) ≤ esize s + (5 * X + 5 : Polynomial ℕ).eval (esize a) := by
  rw [addStepProg_apply]
  rcases s with ⟨bs, acc⟩
  cases bs with
  | nil => simp [addStep, esize_prod, esize_list_cons]; omega
  | cons b bs =>
    have hw : (xorBits a b).length ≤ a.length := by rw [length_xorBits]; exact min_le_left _ _
    have hs := esize_bitStr_le (xorBits a b)
    have ha := length_le_esize_bitStr a
    simp only [addStep, esize_prod, esize_list_cons, eval_add, eval_mul, eval_ofNat, eval_X]
    omega

/-- One globally polynomial-time coefficient addition program. -/
def addCoeffListsProg : PolyTimeFun (List BitStr × List BitStr) (List BitStr) :=
  let scan := foldl addStepProg (X + X * (5 * X + 5))
    (foldBounded_of_additive addStepProg (5 * X + 5) addStep_growth)
  congr (append.comp ((reverse.comp (snd.comp (scan.comp (fst.pair (snd.pair (const [])))))).pair
    (fst.comp (scan.comp (fst.pair (snd.pair (const [])))))))
    (fun q => addCoeffLists q.1 q.2) (by
      rintro ⟨as, bs⟩
      have hstep : addStepProg.step = addStep := by
        funext s a
        exact addStepProg_apply s a
      change finishAdd (as.foldl addStepProg.step (bs, [])) = _
      rw [hstep]
      exact finishAdd_fold as bs [])

@[simp] theorem addCoeffListsProg_apply (as bs : List BitStr) :
    addCoeffListsProg (as, bs) = addCoeffLists as bs := rfl


/-- Horner multiplication of two polynomial coefficient lists. -/
def mulCoeffLists (p : BitStr) : List BitStr → List BitStr → List BitStr
  | [], _ => []
  | a :: as, bs => addCoeffLists (bs.map (mulReduce p a)) (zeroBits p :: mulCoeffLists p as bs)

/-- Each multiplication output has at most the sum of the input coefficient counts. -/
theorem length_mulCoeffLists_le (p : BitStr) (as bs : List BitStr) :
    (mulCoeffLists p as bs).length ≤ as.length + bs.length := by
  induction as with
  | nil => simp [mulCoeffLists]
  | cons a as ih =>
    simp only [mulCoeffLists, length_addCoeffLists, List.length_map, List.length_cons]
    omega

/-- Multiplication preserves valid quotient coefficient widths. -/
theorem mulCoeffLists_width (p : BitStr) (as bs : List BitStr)
    (ha : ∀ a ∈ as, a.length = p.length) :
    ∀ c ∈ mulCoeffLists p as bs, c.length = p.length := by
  induction as with
  | nil => simp [mulCoeffLists]
  | cons a as ih =>
    apply addCoeffLists_width
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact length_mulReduce _ _ _ (ha a (by simp))
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact length_zeroBits p
      · exact ih (fun d hd => ha d (by simp [hd])) c hc

/-- Scalar multiplication has the expected polynomial interpretation. -/
theorem coeffPolynomial_scale [CharP R 2] (z : R) (p a : BitStr) (bs : List BitStr)
    (hz : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    coeffPolynomial z (bs.map (mulReduce p a)) = C (evalBits z a) * coeffPolynomial z bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, coeffPolynomial_cons, evalBits_mulReduce z p a b ha hz, ih, map_mul]
    ring

/-- Horner multiplication agrees with multiplication of the interpreted polynomials. -/
theorem coeffPolynomial_mulCoeffLists [CharP R 2] (z : R) (p : BitStr) (as bs : List BitStr)
    (hz : z ^ p.length = evalBits z p) (ha : ∀ a ∈ as, a.length = p.length) :
    coeffPolynomial z (mulCoeffLists p as bs) = coeffPolynomial z as * coeffPolynomial z bs := by
  induction as with
  | nil => simp [mulCoeffLists]
  | cons a as ih =>
    have ha₀ := ha a (by simp)
    have ha₁ : ∀ b ∈ as, b.length = p.length := fun b hb => ha b (by simp [hb])
    rw [mulCoeffLists, coeffPolynomial_addCoeffLists z _ _ p.length]
    · rw [coeffPolynomial_scale z p a bs hz ha₀, coeffPolynomial_cons, evalBits_zeroBits,
        map_zero, zero_add, ih ha₁, coeffPolynomial_cons]
      ring
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact length_mulReduce _ _ _ ha₀
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact length_zeroBits p
      · exact mulCoeffLists_width p as bs ha₁ c hc

abbrev MulState := BitStr × List BitStr × List BitStr

def mulStep (s : MulState) (a : BitStr) : MulState :=
  (s.1, s.2.1, addCoeffLists (s.2.1.map (mulReduce s.1 a)) (zeroBits s.1 :: s.2.2))

theorem fold_mulStep_shape (pre : List BitStr) (p : BitStr) (bs cs : List BitStr) :
    (pre.foldl mulStep (p, bs, cs)).1 = p ∧ (pre.foldl mulStep (p, bs, cs)).2.1 = bs ∧
      (pre.foldl mulStep (p, bs, cs)).2.2.length ≤ max bs.length cs.length + pre.length := by
  induction pre generalizing cs with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | cons a pre ih =>
    have h := ih (addCoeffLists (bs.map (mulReduce p a)) (zeroBits p :: cs))
    refine ⟨h.1, h.2.1, ?_⟩
    simp only [length_addCoeffLists, List.length_map, List.length_cons] at h
    change (pre.foldl mulStep (p, bs, addCoeffLists (bs.map (mulReduce p a))
      (zeroBits p :: cs))).2.2.length ≤ _
    simp only [List.length_cons]
    omega

theorem fold_mulStep_width (pre : List BitStr) (p : BitStr) (bs cs : List BitStr) (N : ℕ)
    (hp : p.length ≤ N) (ha : ∀ a ∈ pre, a.length ≤ N) (hc : ∀ c ∈ cs, c.length ≤ N) :
    ∀ c ∈ (pre.foldl mulStep (p, bs, cs)).2.2, c.length ≤ N := by
  induction pre generalizing cs with
  | nil => exact hc
  | cons a pre ih =>
    apply ih _ (fun d hd => ha d (by simp [hd]))
    apply addCoeffLists_width_le
    · intro c hc'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc'
      exact (length_mulReduce_le p a b).trans (ha a (by simp))
    · intro c hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · simpa using hp
      · exact hc c hc'

theorem fold_mulStep_eq (as : List BitStr) (p : BitStr) (bs cs : List BitStr) :
    as.foldl mulStep (p, bs, cs) =
      (p, bs, as.foldl (fun acc a => addCoeffLists (bs.map (mulReduce p a)) (zeroBits p :: acc)) cs) := by
  induction as generalizing cs with
  | nil => rfl
  | cons a as ih => exact ih _

def mulStepProg : PolyTimeFun (MulState × BitStr) MulState :=
  let p := fst.comp fst
  let bs := fst.comp (snd.comp fst)
  let cs := snd.comp (snd.comp fst)
  let a := snd
  congr (p.pair (bs.pair (addCoeffListsProg.comp
    ((scaleCoeffProg.comp (bs.pair (p.pair a))).pair (cons (zeroBitsProg.comp p) cs)))))
    (fun q => mulStep q.1 q.2) (by
      rintro ⟨⟨p, bs, cs⟩, a⟩
      change (p, bs, addCoeffLists (scaleCoeffProg (bs, p, a)) (zeroBits p :: cs)) = _
      rfl)

theorem mulStep_bounded : FoldBounded mulStepProg (20 * X ^ 2 + 20 * X + 20) := by
  intro as s pre post heq
  rcases s with ⟨p, bs, cs⟩
  let N := esize (as, p, bs, cs)
  have hs : N = esize as + esize p + esize bs + esize cs + 3 := by simp [N, esize_prod]; omega
  have hp : p.length ≤ N := by have := length_le_esize_bitStr p; omega
  have hb : bs.length ≤ N := by have := length_le_esize_list bs; omega
  have hc : cs.length ≤ N := by have := length_le_esize_list cs; omega
  have hpre : pre.length ≤ N := by
    have := length_le_esize_list as
    have he := congrArg List.length heq
    simp only [List.length_append] at he
    omega
  have ha : ∀ a ∈ pre, a.length ≤ N := by
    intro a ha
    have hm : a ∈ as := by rw [heq]; exact List.mem_append_left _ ha
    have h₁ := esize_mem_le hm
    have h₂ := length_le_esize_bitStr a
    omega
  have hw : ∀ c ∈ cs, c.length ≤ N := by
    intro c hc'
    have h₁ := esize_mem_le hc'
    have h₂ := length_le_esize_bitStr c
    omega
  have hshape := fold_mulStep_shape pre p bs cs
  have hsize := esize_coefficients_le _ N (fold_mulStep_width pre p bs cs N hp ha hw)
  have hn : (pre.foldl mulStep (p, bs, cs)).2.2.length ≤ 3 * N := by omega
  have hm := Nat.mul_le_mul_right (4 * N + 2) hn
  change esize (pre.foldl mulStep (p, bs, cs)) ≤ _
  rw [esize_prod, esize_prod, hshape.1, hshape.2.1]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  change esize p + (esize bs + esize (pre.foldl mulStep (p, bs, cs)).2.2 + 1) + 1 ≤
    20 * N ^ 2 + 20 * N + 20
  nlinarith

/-- A globally polynomial-time product of two supplied-quotient coefficient lists. -/
def mulCoeffListsProg : PolyTimeFun (BitStr × List BitStr × List BitStr) (List BitStr) :=
  let scan := foldl mulStepProg (20 * X ^ 2 + 20 * X + 20) mulStep_bounded
  congr ((snd.comp snd).comp (scan.comp
    ((PolyTimeFun.reverse.comp (fst.comp snd)).pair (fst.pair ((snd.comp snd).pair (const []))))))
    (fun q => mulCoeffLists q.1 q.2.1 q.2.2) (by
      rintro ⟨p, as, bs⟩
      change (as.reverse.foldl mulStep (p, bs, [])).2.2 = _
      rw [fold_mulStep_eq, List.foldl_reverse]
      induction as with
      | nil => rfl
      | cons a as ih =>
        dsimp only at ih ⊢
        simp only [List.foldr_cons, mulCoeffLists, ih])

@[simp] theorem mulCoeffListsProg_apply (p : BitStr) (as bs : List BitStr) :
    mulCoeffListsProg (p, as, bs) = mulCoeffLists p as bs := rfl


/-- A common width bound for the left coefficients and modulus bounds every product coefficient. -/
theorem mulCoeffLists_width_le (p : BitStr) (as bs : List BitStr) (N : ℕ)
    (hp : p.length ≤ N) (ha : ∀ a ∈ as, a.length ≤ N) :
    ∀ c ∈ mulCoeffLists p as bs, c.length ≤ N := by
  induction as with
  | nil => simp [mulCoeffLists]
  | cons a as ih =>
    apply addCoeffLists_width_le
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact (length_mulReduce_le _ _ _).trans (ha a (by simp))
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa using hp
      · exact ih (fun d hd => ha d (by simp [hd])) c hc

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinarySubstitution -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Polynomial-time substitution of a unary-specified positive power -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

/-- Substitute `X^(u.length+1)` by inserting the requested number of zero coefficients.
The exponent is positive by construction; an empty unary parameter means substitution by `X`. -/
def substitutePowerBits (a : BitStr) (u : Unary) : BitStr :=
  normalizeBits (a.flatMap (fun b => b :: List.replicate u.length false))

/-- Substitution has the expected Horner semantics in every commutative ring. -/
theorem evalBits_substitutePowerBits {R : Type*} [CommRing R] (z : R) (a : BitStr) (u : Unary) :
    evalBits z (substitutePowerBits a u) = evalBits (z ^ (u.length + 1)) a := by
  rw [substitutePowerBits, evalBits_normalizeBits]
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [List.flatMap_cons, evalBits_append, ih]
    simp [evalBits_cons]

/-- The executable substitution agrees with Mathlib polynomial composition. -/
theorem polyOfBits_substitutePowerBits (a : BitStr) (u : Unary) :
    polyOfBits (substitutePowerBits a u) = (polyOfBits a).comp (X ^ (u.length + 1)) := by
  rw [polyOfBits_eq_evalBits, evalBits_substitutePowerBits]
  exact (eval₂_polyOfBits Polynomial.C (X ^ (u.length + 1)) a).symm

noncomputable def coefficientBlockProg : PolyTimeFun (Bool × Unary) BitStr :=
  cons fst (replicate.comp (snd.pair (const false)))

noncomputable def flattenCoefficientsProg : PolyTimeFun (List BitStr) BitStr :=
  congr ((foldlAdd append X (by
    intro l r
    have h := esize_list_append l r
    simp only [append_apply, eval_X]
    omega)).comp ((PolyTimeFun.id _).pair (const []))) List.flatten (by
      intro l
      change l.foldl (fun a b => a ++ b) [] = l.flatten
      simpa using (List.foldl_append_eq_append (l := l) (l' := []) (f := fun b => b)))

/-- A fixed ambient program for positive-power substitution on arbitrary coefficient lists. -/
noncomputable def substitutePowerBitsProg : PolyTimeFun (BitStr × Unary) BitStr :=
  congr (normalizeBitsProg.comp (flattenCoefficientsProg.comp (mapWith coefficientBlockProg)))
    (fun s => substitutePowerBits s.1 s.2) (by
      intro s
      change normalizeBits (List.flatten (s.1.map
        (fun b => b :: List.replicate s.2.length false))) = _
      simp only [substitutePowerBits, List.flatMap_def])

@[simp] theorem substitutePowerBitsProg_apply (a : BitStr) (u : Unary) :
    substitutePowerBitsProg (a, u) = substitutePowerBits a u := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryFactorizationCanonical -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Canonical factor outputs and the executable irreducibility test -/

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Polynomial BinaryPolynomial

/-- Every printed factor uses a canonical coefficient representation. -/
theorem factorBitsProg_canonical (p : BitStr) :
    ∀ a ∈ factorBitsProg p, a = [] ∨ a.getLastD false = true := by
  intro a ha
  change a ∈ (quotientComponentsProg p).map
    (fun e => gcdBits (p ++ [true]) (xorBits e (oneBits p))) at ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact gcdBits_canonical _ _

/-- Factorization of a canonical full polynomial reconstructs it. -/
theorem factor_dropLast_prod (a : BitStr) (ha : a.getLastD false = true)
    (hp : 0 < (polyOfBits a).natDegree) (hs : Squarefree (polyOfBits a)) :
    ((factorBitsProg a.dropLast).map polyOfBits).prod = polyOfBits a := by
  have hd := natDegree_add_one_of_getLast a ha
  apply factorBitsProg_prod (polyOfBits a) (monic_polyOfBits_of_getLast a ha)
  · simp only [List.length_dropLast]; omega
  · rw [dropLast_append_true a ha]
  · intro he
    have hl := congrArg List.length he
    simp only [List.length_dropLast, List.length_nil] at hl
    omega
  · exact hs

/-- Every factor of a positive-degree squarefree canonical polynomial is irreducible. -/
theorem factor_dropLast_factors (a : BitStr) (ha : a.getLastD false = true)
    (hp : 0 < (polyOfBits a).natDegree) (hs : Squarefree (polyOfBits a)) :
    ∀ b ∈ factorBitsProg a.dropLast,
      b.getLastD false = true ∧ (polyOfBits b).Monic ∧ Irreducible (polyOfBits b) := by
  have hd := natDegree_add_one_of_getLast a ha
  have hf := factorBitsProg_factors (polyOfBits a) (monic_polyOfBits_of_getLast a ha)
    a.dropLast (by simp only [List.length_dropLast]; omega)
    (by rw [dropLast_append_true a ha])
    (by intro he; have hl := congrArg List.length he
        simp only [List.length_dropLast, List.length_nil] at hl; omega) hs
  intro b hb
  have hi := hf b hb
  refine ⟨?_, hi⟩
  rcases factorBitsProg_canonical a.dropLast b hb with h | h
  · subst b
    exact (hi.2.ne_zero (by simp [polyOfBits])).elim
  · exact h

/-- Positive-degree inputs always produce at least one factor. -/
theorem factor_dropLast_ne_nil (a : BitStr) (ha : a.getLastD false = true)
    (hp : 0 < (polyOfBits a).natDegree) (hs : Squarefree (polyOfBits a)) :
    factorBitsProg a.dropLast ≠ [] := by
  intro h
  have he := factor_dropLast_prod a ha hp hs
  rw [h, List.map_nil, List.prod_nil] at he
  rw [← he, natDegree_one] at hp
  omega

/-- The list stopping test is exactly irreducibility on valid factorization inputs. -/
theorem factor_dropLast_tail_isEmpty_iff (a : BitStr) (ha : a.getLastD false = true)
    (hp : 0 < (polyOfBits a).natDegree) (hs : Squarefree (polyOfBits a)) :
    (factorBitsProg a.dropLast).tail.isEmpty = true ↔ Irreducible (polyOfBits a) := by
  have hprod := factor_dropLast_prod a ha hp hs
  have hfac := factor_dropLast_factors a ha hp hs
  have hne := factor_dropLast_ne_nil a ha hp hs
  cases hl : factorBitsProg a.dropLast with
  | nil => exact (hne hl).elim
  | cons b l =>
    rw [hl] at hprod hfac
    cases l with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
      simp only [List.tail_cons, List.isEmpty_nil, true_iff]
      rw [← hprod]
      exact (hfac b (by simp)).2.2
    | cons c l =>
      simp only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, false_iff]
      intro hi
      have hbi := (hfac b (by simp)).2.2
      have hci := (hfac c (by simp)).2.2
      simp only [List.map_cons, List.prod_cons] at hprod
      have hu := (hi.isUnit_or_isUnit hprod.symm).resolve_left hbi.not_isUnit
      exact hci.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right _ _) hu)

end MIPRE.LowDegree.BinaryQuotient

end

/- MIPRE.Foundations.LowDegree.BinaryArtinSchreierTower -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # A uniform effective step of the binary Artin–Schreier tower -/

noncomputable section

namespace MIPRE.LowDegree.BinaryArtinSchreier

open Cost Cost.PolyTimeFun BinaryPolynomial BinaryQuotient Polynomial

/-- The canonical quotient root, computed by multiplying the encoded unit by `X`. -/
def rootVectorBits (p : BitStr) : BitStr := shiftReduce p (oneBits p)

@[simp] theorem rootVectorBits_length (p : BitStr) : (rootVectorBits p).length = p.length := by
  exact length_shiftReduce p _ (length_oneBits p)

theorem evalBits_rootVectorBits {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (p : BitStr) (hp : p ≠ []) (hz : z ^ p.length = evalBits z p) :
    evalBits z (rootVectorBits p) = z := by
  rw [rootVectorBits, evalBits_shiftReduce z p _ (length_oneBits p) hz,
    evalBits_oneBits z p hp, mul_one]

/-- The uniform parameter `α³ + α²` in the supplied quotient. -/
def cubicParameterBits (p : BitStr) : BitStr :=
  let x := rootVectorBits p
  let y := mulReduce p x x
  xorBits (mulReduce p y x) y

@[simp] theorem cubicParameterBits_length (p : BitStr) :
    (cubicParameterBits p).length = p.length := by
  simp only [cubicParameterBits, length_xorBits,
    length_mulReduce p _ _ (rootVectorBits_length p)]
  rw [length_mulReduce p _ _ (length_mulReduce p _ _ (rootVectorBits_length p))]
  exact min_self _

theorem evalBits_cubicParameterBits {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (p : BitStr) (hp : p ≠ []) (hz : z ^ p.length = evalBits z p) :
    evalBits z (cubicParameterBits p) = z ^ 3 + z ^ 2 := by
  have hx := rootVectorBits_length p
  have hy := length_mulReduce p (rootVectorBits p) (rootVectorBits p) hx
  rw [cubicParameterBits, evalBits_xor z _ _ (by
    rw [length_mulReduce p _ _ hy, hy]), evalBits_mulReduce z p _ _ hy hz,
    evalBits_mulReduce z p _ _ hx hz, evalBits_rootVectorBits z p hp hz]
  ring

def rootVectorBitsProg : PolyTimeFun BitStr BitStr :=
  shiftReduceProg.comp ((PolyTimeFun.id _).pair oneBitsProg)

def cubicParameterBitsProg : PolyTimeFun BitStr BitStr :=
  let x := rootVectorBitsProg
  let y := mulReduceProg.comp ((PolyTimeFun.id _).pair (x.pair x))
  xorBitsProg.comp ((mulReduceProg.comp ((PolyTimeFun.id _).pair (y.pair x))).pair y)

@[simp] theorem rootVectorBitsProg_apply (p : BitStr) : rootVectorBitsProg p = rootVectorBits p := rfl
@[simp] theorem cubicParameterBitsProg_apply (p : BitStr) :
    cubicParameterBitsProg p = cubicParameterBits p := rfl

/-- Form the parameter's complete Frobenius product and substitute `X² + X`. -/
def towerStepBits (p : BitStr) : BitStr :=
  substituteArtinSchreierBits (orbitPolynomialBits (unary p.length) p (cubicParameterBits p))

/-- A single ambient program for one tower step, valid also on malformed moduli. -/
def towerStepBitsProg : PolyTimeFun BitStr BitStr :=
  substituteArtinSchreierBitsProg.comp (orbitPolynomialBitsProg.comp
    (length.pair ((PolyTimeFun.id _).pair cubicParameterBitsProg)))

@[simp] theorem towerStepBitsProg_apply (p : BitStr) : towerStepBitsProg p = towerStepBits p := rfl

/-- The coefficient list of the parameter's complete old-field Frobenius product. -/
def parameterOrbitBits (p : BitStr) : BitStr :=
  orbitPolynomialBits (unary p.length) p (cubicParameterBits p)

@[simp] theorem parameterOrbitBits_length (p : BitStr) :
    (parameterOrbitBits p).length = p.length + 1 := by
  simp [parameterOrbitBits, orbitPolynomialBits, descendBits, unary]

local instance quotientFintype (p : BitStr) : Fintype (AdjoinRoot (polyOfBits (p ++ [true]))) :=
  Fintype.ofEquiv (Fin (polyOfBits (p ++ [true])).natDegree → ZMod 2)
    (coordinateEquiv _ (monic_polyOfBits_append_true p)).symm.toEquiv

local instance quotientFiniteDimensional (p : BitStr) :
    Module.Finite (ZMod 2) (AdjoinRoot (polyOfBits (p ++ [true]))) :=
  (monic_polyOfBits_append_true p).finite_adjoinRoot

local instance quotientCharP (p : BitStr) [Fact (Irreducible (polyOfBits (p ++ [true])))] :
    CharP (AdjoinRoot (polyOfBits (p ++ [true]))) 2 :=
  charP_of_injective_ringHom (AdjoinRoot.of _).injective 2

theorem quotient_finrank (p : BitStr) :
    Module.finrank (ZMod 2) (AdjoinRoot (polyOfBits (p ++ [true]))) = p.length := by
  rw [(AdjoinRoot.powerBasis' (monic_polyOfBits_append_true p)).finrank]
  exact natDegree_polyOfBits_append_true p

theorem quotient_pow_card (p : BitStr) [Fact (Irreducible (polyOfBits (p ++ [true])))]
    (x : AdjoinRoot (polyOfBits (p ++ [true]))) : x ^ (2 ^ p.length) = x := by
  have hcard : Fintype.card (AdjoinRoot (polyOfBits (p ++ [true]))) = 2 ^ p.length := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, quotient_finrank]
  rw [← hcard]
  exact FiniteField.pow_card x

/-- The descended complete orbit is monic of the old field degree and annihilates
its cubic parameter; repeated conjugates cause no difficulty. -/
theorem parameterOrbitBits_spec (p : BitStr) [Fact (Irreducible (polyOfBits (p ++ [true])))]
    (hp : p ≠ []) :
    (polyOfBits (parameterOrbitBits p)).Monic ∧
      (polyOfBits (parameterOrbitBits p)).natDegree = p.length ∧
      aeval (AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 3 +
        AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 2)
        (polyOfBits (parameterOrbitBits p)) = 0 := by
  let f := polyOfBits (p ++ [true])
  have hm : f.Monic := monic_polyOfBits_append_true p
  have hd : p.length = f.natDegree := (natDegree_polyOfBits_append_true p).symm
  have hc : evalBits (AdjoinRoot.root f) (cubicParameterBits p) ^
      (2 ^ (unary p.length).length) = evalBits (AdjoinRoot.root f) (cubicParameterBits p) := by
    simpa [unary] using quotient_pow_card p (evalBits (AdjoinRoot.root f) (cubicParameterBits p))
  have hs := orbitPolynomialBits_monic_natDegree f hm (unary p.length) p (cubicParameterBits p)
    hd rfl hp (cubicParameterBits_length p) hc
  refine ⟨hs.1, by simpa [parameterOrbitBits, unary] using hs.2, ?_⟩
  have he := evalBits_cubicParameterBits (AdjoinRoot.root f) p hp (root_eq f p rfl)
  rw [← he, aeval_def, eval₂_eq_eval_map, parameterOrbitBits,
    map_orbitPolynomialBits f hm (unary p.length) p (cubicParameterBits p) hd rfl hp
      (cubicParameterBits_length p) hc]
  exact eval_orbitPolynomial _ _ (by simpa [unary] using List.length_pos_iff.mpr hp)

/-- One valid power-of-two tower stage gives the next irreducible flat binary polynomial. -/
theorem towerStepBits_irreducible (p : BitStr)
    [Fact (Irreducible (polyOfBits (p ++ [true])))] (t : ℕ) (hd : p.length = 2 ^ t)
    (hc : Irreducible (quadratic
      (AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 3 +
        AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 2))) :
    Irreducible (polyOfBits (towerStepBits p)) := by
  have hp : p ≠ [] := List.length_pos_iff.mp (by rw [hd]; positivity)
  obtain ⟨hg, hgd, hgz⟩ := parameterOrbitBits_spec p hp
  have h := comp_quadratic_irreducible t ((quotient_finrank p).trans hd) _ hc
    (polyOfBits (parameterOrbitBits p)) hg (hgd.trans hd) hgz
  simpa only [towerStepBits, polyOfBits_substituteArtinSchreierBits, quadratic, C_0,
    add_zero, parameterOrbitBits] using h

/-- The normalized step output has exactly the doubled degree plus its leading bit. -/
theorem towerStepBits_monic_natDegree (p : BitStr)
    [Fact (Irreducible (polyOfBits (p ++ [true])))] (hp : p ≠ []) :
    (polyOfBits (towerStepBits p)).Monic ∧
      (polyOfBits (towerStepBits p)).natDegree = 2 * p.length := by
  obtain ⟨hg, hd, _⟩ := parameterOrbitBits_spec p hp
  have hq : (X ^ 2 + X : (ZMod 2)[X]).Monic := by
    simpa [quadratic] using quadratic_monic (0 : ZMod 2)
  have hqd : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
    simpa [quadratic] using quadratic_natDegree (0 : ZMod 2)
  change (polyOfBits (substituteArtinSchreierBits (parameterOrbitBits p))).Monic ∧ _
  rw [polyOfBits_substituteArtinSchreierBits]
  constructor
  · exact hg.comp hq (by rw [hqd]; decide)
  · rw [towerStepBits, polyOfBits_substituteArtinSchreierBits, natDegree_comp, hqd]
    change (polyOfBits (parameterOrbitBits p)).natDegree * 2 = _
    rw [hd, Nat.mul_comm]

set_option maxHeartbeats 2000000 in
/-- The effective flat step preserves the invariant for its canonical quotient root. -/
theorem towerStepBits_cubic (p : BitStr)
    [Fact (Irreducible (polyOfBits (p ++ [true])))] (t : ℕ) (hd : p.length = 2 ^ t)
    (hc : Irreducible (quadratic
      (AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 3 +
        AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 2))) :
    let : Fact (Irreducible (polyOfBits (towerStepBits p))) :=
      ⟨towerStepBits_irreducible p t hd hc⟩
    Irreducible (quadratic
      (AdjoinRoot.root (polyOfBits (towerStepBits p)) ^ 3 +
        AdjoinRoot.root (polyOfBits (towerStepBits p)) ^ 2)) := by
  have hp : p ≠ [] := List.length_pos_iff.mp (by rw [hd]; positivity)
  obtain ⟨hg, hgd, hgz⟩ := parameterOrbitBits_spec p hp
  have h := comp_quadratic_cubic_irreducible t ((quotient_finrank p).trans hd) _ hc
    (polyOfBits (parameterOrbitBits p)) hg (hgd.trans hd) hgz
  have he : polyOfBits (towerStepBits p) =
      (polyOfBits (parameterOrbitBits p)).comp (quadratic (0 : ZMod 2)) := by
    rw [towerStepBits, polyOfBits_substituteArtinSchreierBits]
    simp only [quadratic, C_0, add_zero, parameterOrbitBits]
  exact cubic_irreducible_congr he (towerStepBits_irreducible p t hd hc)
    (comp_quadratic_irreducible t ((quotient_finrank p).trans hd) _ hc
      (polyOfBits (parameterOrbitBits p)) hg (hgd.trans hd) hgz) h

/-- Normalization leaves a true leading bit on every valid step output. -/
theorem towerStepBits_getLast (p : BitStr)
    [Fact (Irreducible (polyOfBits (p ++ [true])))] (hp : p ≠ []) :
    (towerStepBits p).getLastD false = true := by
  have hm := (towerStepBits_monic_natDegree p hp).1
  rcases normalizeBits_getLast
    ((parameterOrbitBits p).foldr (fun b s => artinSchreierStep s b) []) with h | h
  · have he : towerStepBits p = [] := h
    exact (hm.ne_zero (by rw [he]; rfl)).elim
  · exact h

/-- A valid step has doubled lower-coefficient width. -/
theorem towerStepBits_length (p : BitStr)
    [Fact (Irreducible (polyOfBits (p ++ [true])))] (hp : p ≠ []) :
    (towerStepBits p).length = 2 * p.length + 1 := by
  rw [← natDegree_add_one_of_getLast _ (towerStepBits_getLast p hp),
    (towerStepBits_monic_natDegree p hp).2]

/-- The seed is the specified degree-two polynomial. -/
theorem initial_polynomial : polyOfBits [true, true, true] = quadratic (1 : ZMod 2) := by
  simp only [polyOfBits_cons, show polyOfBits [] = 0 from rfl, ofBool, if_true, mul_zero, add_zero, C_1,
    quadratic]
  ring

/-- A valid stage records the exact power-of-two width and the cubic no-root invariant. -/
structure TowerInvariant (p : BitStr) (t : ℕ) : Prop where
  width : p.length = 2 ^ (t + 1)
  irreducible : Irreducible (polyOfBits (p ++ [true]))
  cubic : let : Fact (Irreducible (polyOfBits (p ++ [true]))) := ⟨irreducible⟩
    Irreducible (quadratic
      (AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 3 +
        AdjoinRoot.root (polyOfBits (p ++ [true])) ^ 2))

/-- The initial stage satisfies the reusable tower invariant. -/
theorem initial_invariant : TowerInvariant [true, true] 0 := by
  have hi : Irreducible (polyOfBits ([true, true] ++ [true])) := by
    simpa only [List.cons_append, List.nil_append, initial_polynomial] using binary_initial_irreducible
  refine ⟨rfl, hi, ?_⟩
  exact cubic_irreducible_congr initial_polynomial hi binary_initial_irreducible
    (cubic_quadratic_irreducible (1 : ZMod 2) binary_initial_irreducible)

set_option maxHeartbeats 2000000 in
/-- Dropping the normalized leading bit prepares the next supplied modulus. -/
theorem towerStep_invariant (p : BitStr) (t : ℕ) (h : TowerInvariant p t) :
    TowerInvariant (towerStepBits p).dropLast (t + 1) := by
  let : Fact (Irreducible (polyOfBits (p ++ [true]))) := ⟨h.irreducible⟩
  have hp : p ≠ [] := List.length_pos_iff.mp (by rw [h.width]; positivity)
  have he : (towerStepBits p).dropLast ++ [true] = towerStepBits p :=
    dropLast_append_true _ (towerStepBits_getLast p hp)
  have hi := towerStepBits_irreducible p (t + 1) h.width h.cubic
  refine ⟨?_, he.symm ▸ hi, ?_⟩
  · rw [List.length_dropLast, towerStepBits_length p hp, Nat.add_sub_cancel, h.width,
      pow_succ]
    simp only [pow_succ]
    ring
  · exact cubic_irreducible_congr (congrArg polyOfBits he) (he.symm ▸ hi) hi
      (towerStepBits_cubic p (t + 1) h.width h.cubic)

end MIPRE.LowDegree.BinaryArtinSchreier

end

end

/- MIPRE.Foundations.LowDegree.BinaryTraceBits -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Explicit polynomial-time Frobenius-stride traces -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun BinaryPolynomial Polynomial

/-- Repeat squaring once per unary stride bit. -/
def squareFuel (s : SquareState) (_ : Unit) : SquareState := squareStep s

theorem fold_squareFuel (u : Unary) (s : SquareState) :
    u.foldl squareFuel s = squareStep^[u.length] s := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simpa only [List.foldl_cons, List.length_cons,
      Function.iterate_succ_apply, squareFuel] using ih (squareStep s)

def squareFuelProg : PolyTimeFun (SquareState × Unit) SquareState :=
  (fst.comp fst).pair (squareProg.comp fst)

theorem squareFuel_bounded : FoldBounded squareFuelProg (5 * X + 5) := by
  intro l s pre post _
  change esize (pre.foldl squareFuel s) ≤ _
  rw [fold_squareFuel]
  obtain ⟨hm, hw⟩ := iterate_squareStep_shape pre.length s
  have ha := esize_bitStr_le (squareStep^[pre.length] s).2
  have hb := length_le_esize_bitStr s.2
  have hs : esize s = esize s.1 + esize s.2 + 1 := rfl
  rw [esize_prod, hm]
  simp only [esize_prod, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- A supplied unary number of squarings in the explicit binary quotient. -/
def frobeniusBits (u : Unary) (p a : BitStr) : BitStr :=
  (squareStep^[u.length] (p, a)).2

/-- The stride Frobenius program is globally polynomially bounded. -/
def frobeniusBitsProg : PolyTimeFun (Unary × BitStr × BitStr) BitStr :=
  snd.comp (foldl squareFuelProg (5 * X + 5) squareFuel_bounded)

@[simp] theorem frobeniusBitsProg_apply (u : Unary) (p a : BitStr) :
    frobeniusBitsProg (u, p, a) = frobeniusBits u p a := by
  change (u.foldl squareFuel (p, a)).2 = _
  rw [fold_squareFuel]
  rfl

/-- Repeated squaring never increases even a malformed coefficient width. -/
theorem frobeniusBits_width_le (u : Unary) (p a : BitStr) :
    (frobeniusBits u p a).length ≤ a.length := (iterate_squareStep_shape u.length (p, a)).2

/-- The modulus width is preserved on valid quotient elements. -/
theorem frobeniusBits_width (u : Unary) (p a : BitStr) (ha : a.length = p.length) :
    (frobeniusBits u p a).length = p.length := iterate_squareStep_width u.length p a ha

/-- The supplied stride is the exponent of the Frobenius iterate. -/
theorem evalBits_frobeniusBits {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (u : Unary) (p a : BitStr) (hz : z ^ p.length = evalBits z p)
    (ha : a.length = p.length) :
    evalBits z (frobeniusBits u p a) = evalBits z a ^ (2 ^ u.length) :=
  evalBits_iterate_squareStep z u.length p a hz ha

/-- Stride, modulus, accumulated sum, and the current Frobenius conjugate. -/
abbrev TraceState := Unary × BitStr × BitStr × BitStr

/-- Add the current conjugate and advance by the fixed Frobenius stride. -/
def traceStep (s : TraceState) (_ : Unit) : TraceState :=
  (s.1, s.2.1, xorBits s.2.2.1 s.2.2.2, frobeniusBits s.1 s.2.1 s.2.2.2)

/-- All runtime state widths stay below their initial widths. -/
theorem fold_traceStep_shape (u : Unary) (s : TraceState) :
    (u.foldl traceStep s).1 = s.1 ∧ (u.foldl traceStep s).2.1 = s.2.1 ∧
    (u.foldl traceStep s).2.2.1.length ≤ s.2.2.1.length ∧
    (u.foldl traceStep s).2.2.2.length ≤ s.2.2.2.length := by
  induction u generalizing s with
  | nil => exact ⟨rfl, rfl, le_rfl, le_rfl⟩
  | cons b u ih =>
    obtain ⟨hr, hp, hc, ha⟩ := ih (traceStep s b)
    refine ⟨hr, hp, hc.trans ?_, ha.trans (frobeniusBits_width_le ..)⟩
    simp only [traceStep, xorBits, List.length_zipWith]
    exact min_le_left _ _

/-- Both active coefficient vectors retain the modulus width. -/
theorem fold_traceStep_width (u r : Unary) (p c a : BitStr)
    (hc : c.length = p.length) (ha : a.length = p.length) :
    (u.foldl traceStep (r, p, c, a)).2.2.1.length = p.length ∧
    (u.foldl traceStep (r, p, c, a)).2.2.2.length = p.length := by
  induction u generalizing c a with
  | nil => exact ⟨hc, ha⟩
  | cons b u ih =>
    exact ih _ _ (by simp [length_xorBits, hc, ha]) (frobeniusBits_width r p a ha)

/-- The loop computes the trace-shaped sum, with the supplied initial accumulator. -/
theorem evalBits_fold_traceStep {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (u r : Unary) (p c a : BitStr) (hz : z ^ p.length = evalBits z p)
    (hc : c.length = p.length) (ha : a.length = p.length) :
    evalBits z (u.foldl traceStep (r, p, c, a)).2.2.1 =
      evalBits z c + ∑ i ∈ Finset.range u.length, evalBits z a ^ (2 ^ (r.length * i)) := by
  induction u generalizing c a with
  | nil => simp
  | cons b u ih =>
    change evalBits z (u.foldl traceStep
      (r, p, xorBits c a, frobeniusBits r p a)).2.2.1 = _
    rw [ih _ _ (by simp [length_xorBits, hc, ha]) (frobeniusBits_width r p a ha),
      evalBits_xor z c a (hc.trans ha.symm), evalBits_frobeniusBits z r p a hz ha]
    have hs : ∑ i ∈ Finset.range u.length,
        (evalBits z a ^ (2 ^ r.length)) ^ (2 ^ (r.length * i)) =
        ∑ i ∈ Finset.range u.length, evalBits z a ^ (2 ^ (r.length * (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_mul, ← pow_add]
      congr 2
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, pow_one]
    ring

def traceStepProg : PolyTimeFun (TraceState × Unit) TraceState :=
  let r := fst.comp fst
  let p := fst.comp (snd.comp fst)
  let c := fst.comp (snd.comp (snd.comp fst))
  let a := snd.comp (snd.comp (snd.comp fst))
  congr (r.pair (p.pair ((xorBitsProg.comp (c.pair a)).pair
    (frobeniusBitsProg.comp (r.pair (p.pair a))))))
    (fun s => traceStep s.1 s.2) (by
      intro s
      simp only [r, p, c, a, comp_apply, pair_apply, fst_apply, snd_apply,
        xorBitsProg_apply, frobeniusBitsProg_apply]
      rfl)

theorem traceStep_bounded : FoldBounded traceStepProg (10 * X + 10) := by
  intro l s pre post _
  change esize (pre.foldl traceStep s) ≤ _
  obtain ⟨hr, hp, hc, ha⟩ := fold_traceStep_shape pre s
  have hce := esize_bitStr_le (pre.foldl traceStep s).2.2.1
  have hae := esize_bitStr_le (pre.foldl traceStep s).2.2.2
  have hc0 := length_le_esize_bitStr s.2.2.1
  have ha0 := length_le_esize_bitStr s.2.2.2
  have hs : esize s = esize s.1 + (esize s.2.1 +
    (esize s.2.2.1 + esize s.2.2.2 + 1) + 1) + 1 := rfl
  change esize (pre.foldl traceStep s).1 + (esize (pre.foldl traceStep s).2.1 +
    (esize (pre.foldl traceStep s).2.2.1 + esize (pre.foldl traceStep s).2.2.2 + 1) + 1) + 1 ≤ _
  rw [hr, hp]
  simp only [esize_prod, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- The binary vector for the sum of the requested Frobenius-stride conjugates. -/
def traceBits (m r : Unary) (p a : BitStr) : BitStr :=
  (m.foldl traceStep (r, p, zeroBits p, a)).2.2.1

/-- One globally polynomial-time program computes every such modular trace sum. -/
def traceBitsProg : PolyTimeFun (Unary × Unary × BitStr × BitStr) BitStr :=
  let m := fst
  let r := fst.comp snd
  let p := fst.comp (snd.comp snd)
  let a := snd.comp (snd.comp snd)
  (fst.comp (snd.comp snd)).comp
    ((foldl traceStepProg (10 * X + 10) traceStep_bounded).comp
      (m.pair (r.pair (p.pair ((zeroBitsProg.comp p).pair a)))))

@[simp] theorem traceBitsProg_apply (m r : Unary) (p a : BitStr) :
    traceBitsProg (m, r, p, a) = traceBits m r p a := by
  simp only [traceBitsProg, comp_apply, pair_apply, fst_apply, snd_apply, zeroBitsProg_apply]
  rfl

/-- The modular trace output has exactly the field representation width. -/
theorem traceBits_width (m r : Unary) (p a : BitStr) (ha : a.length = p.length) :
    (traceBits m r p a).length = p.length :=
  (fold_traceStep_width m r p (zeroBits p) a (length_zeroBits p) ha).1

/-- The program's semantics are the finite sum used in Shoup's trace construction. -/
theorem evalBits_traceBits {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (m r : Unary) (p a : BitStr) (hz : z ^ p.length = evalBits z p)
    (ha : a.length = p.length) :
    evalBits z (traceBits m r p a) =
      ∑ i ∈ Finset.range m.length, evalBits z a ^ (2 ^ (r.length * i)) := by
  simpa only [traceBits, evalBits_zeroBits, zero_add] using
    evalBits_fold_traceStep z m r p (zeroBits p) a hz (length_zeroBits p) ha

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryNonresidueAlgebra -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Algebraic progress and stopping criteria for auxiliary root lifting -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Polynomial

/-- Extracting one more prime root increases its prime-power order by exactly one power. -/
theorem primitiveRoot_of_prime_power_root {M : Type*} [CommMonoid M]
    (x : M) (q s : ℕ) (hq : q.Prime) (hs : 0 < s)
    (hx : IsPrimitiveRoot (x ^ q) (q ^ s)) : IsPrimitiveRoot x (q ^ (s + 1)) := by
  have hd : q ^ s ∣ orderOf x := by
    rw [hx.eq_orderOf]
    exact orderOf_pow_dvd q
  have hqdiv : q ∣ orderOf x := (dvd_pow_self q hs.ne').trans hd
  have horder : orderOf x / q = q ^ s := by
    rw [← orderOf_pow_of_dvd hq.ne_zero hqdiv]
    exact hx.eq_orderOf.symm
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [pow_succ, ← horder, Nat.div_mul_cancel hqdiv]

/-- An irreducible monic polynomial cannot have a root in a smaller-dimensional extension. -/
theorem aeval_ne_zero_of_finrank_lt {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (g : Polynomial F) (hg : g.Monic) (hi : Irreducible g)
    (hd : Module.finrank F K < g.natDegree) (x : K) : aeval x g ≠ 0 := by
  intro hx
  have he := minpoly.eq_of_irreducible_of_monic hi hx hg
  rw [he] at hd
  exact (not_lt_of_ge (minpoly.natDegree_le (A := F) x)) hd

/-- Irreducibility of the substituted polynomial certifies a nonresidue at the old root.
This is the soundness of the executable singleton-factor stopping test. -/
theorem nonresidue_of_irreducible_comp {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (f : Polynomial F) (hf : f.Monic)
    (hd : Module.finrank F K = f.natDegree) (hp : 0 < f.natDegree)
    (q : ℕ) (hq : 1 < q) (a : K) (ha : aeval a f = 0)
    (hi : Irreducible (f.comp (X ^ q))) : ∀ b : K, b ^ q ≠ a := by
  intro b hb
  have hq0 : q ≠ 0 := by omega
  have hm : (f.comp (X ^ q)).Monic := hf.comp (monic_X.pow q) (by simpa using hq0)
  have hdeg : Module.finrank F K < (f.comp (X ^ q)).natDegree := by
    rw [hd, natDegree_comp, natDegree_X_pow]
    nlinarith
  apply aeval_ne_zero_of_finrank_lt (f.comp (X ^ q)) hm hi hdeg b
  rw [aeval_def, eval₂_comp]
  simpa only [eval₂_pow, eval₂_X, hb, ← aeval_def] using ha

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryResidueFactors -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Equal-degree factors in a successful auxiliary root lift -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Polynomial

/-- A residue root forces the substituted polynomial to divide the multiplicative
field polynomial. This exponentially large polynomial is only a proof device. -/
theorem comp_dvd_card_sub_one_of_residue {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype K] (f : Polynomial F) (hi : Irreducible f)
    (a b : K) (ha : aeval a f = 0) (ha0 : a ≠ 0) (q : ℕ)
    (hq : q ∣ Fintype.card K - 1) (hb : b ^ q = a) :
    f.comp (X ^ q) ∣ X ^ (Fintype.card K - 1) - 1 := by
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    by_cases hq0 : q = 0
    · subst q
      have hc : Fintype.card K - 1 = 0 := by simpa using hq
      have hc2 := Fintype.one_lt_card (α := K)
      omega
    · exact ha0 (by simpa [zero_pow hq0] using hb.symm)
  have hp : a ^ ((Fintype.card K - 1) / q) = 1 := by
    rw [← hb, ← pow_mul, Nat.mul_div_cancel' hq]
    exact FiniteField.pow_card_sub_one_eq_one b hb0
  have hf : f ∣ X ^ ((Fintype.card K - 1) / q) - 1 :=
    (hi.dvd_iff_aeval_eq_zero ha).mp (by simp [hp])
  have hc := map_dvd (compRingHom (X ^ q)) hf
  simpa only [coe_compRingHom_apply, sub_comp, pow_comp, X_comp, one_comp,
    ← pow_mul, Nat.mul_div_cancel' hq] using hc

/-- A factor of a power substitution has at least the original irreducible degree. -/
theorem natDegree_le_of_dvd_comp_power {F : Type*} [Field F]
    (f g : Polynomial F) (hf : f.Monic) (hi : Irreducible f) (hg : Irreducible g)
    (q : ℕ) (hd : g ∣ f.comp (X ^ q)) : f.natDegree ≤ g.natDegree := by
  let : Fact (Irreducible g) := ⟨hg⟩
  let : Module.Finite F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have hz : aeval (AdjoinRoot.root g ^ q) f = 0 := by
    have hroot : aeval (AdjoinRoot.root g) (f.comp (X ^ q)) = 0 :=
      by simpa only [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] using hd
    simpa only [aeval_def, eval₂_comp, eval₂_pow, eval₂_X] using hroot
  have hm := minpoly.eq_of_irreducible_of_monic hi hz hf
  rw [hm]
  have hdim : Module.finrank F (AdjoinRoot g) = g.natDegree :=
    (AdjoinRoot.powerBasis hg.ne_zero).finrank
  simpa only [hdim] using (minpoly.natDegree_le (A := F) (AdjoinRoot.root g ^ q))

/-- Every irreducible factor in a residue lift has exactly the old degree. -/
theorem residue_factor_natDegree {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Fintype K] (f g : Polynomial F) (hf : f.Monic)
    (hi : Irreducible f) (hg : Irreducible g)
    (hcard : Fintype.card K = Nat.card F ^ f.natDegree)
    (a b : K) (ha : aeval a f = 0) (ha0 : a ≠ 0) (q : ℕ)
    (hq : q ∣ Fintype.card K - 1) (hb : b ^ q = a)
    (hd : g ∣ f.comp (X ^ q)) : g.natDegree = f.natDegree := by
  have hdiv := hd.trans (comp_dvd_card_sub_one_of_residue f hi a b ha ha0 q hq hb)
  have hfield : g ∣ X ^ Nat.card F ^ f.natDegree - X := by
    have hc : 1 ≤ Fintype.card K := Fintype.card_pos
    have hx : (X : Polynomial F) ^ Fintype.card K - X =
        X * (X ^ (Fintype.card K - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hc]
    rw [← hcard, hx]
    exact dvd_mul_of_dvd_right hdiv X
  have hdeg := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hfield
  exact Nat.le_antisymm (Nat.le_of_dvd hi.natDegree_pos hdeg)
    (natDegree_le_of_dvd_comp_power f g hf hi hg q hd)

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryNonresidueLoop -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# Bounded auxiliary root lifting

This is the specified program for the odd-prime auxiliary stage. It repeatedly
factors `f(X^q)`, retaining the current `f` once factorization returns at most one
factor. Nonterminal choices are clipped to the initial seed width, ensuring a
global runtime bound even on malformed inputs. The statements here establish
execution and size bounds; the nonresidue and termination correctness theorems
are separate algebraic obligations.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

/-- Exponent minus one in unary, coefficient cap, done flag, and current polynomial. -/
abbrev NonresidueState := Unary × Unary × Bool × BitStr

/-- Factor the positive-power substitution in the current candidate. -/
noncomputable def liftCandidates (s : NonresidueState) : List BitStr :=
  BinaryQuotient.factorBitsProg ((substitutePowerBits s.2.2.2 s.1).dropLast)

/-- One bounded root-lifting step, retaining the old polynomial at the stopping test. -/
noncomputable def nonresidueStep (s : NonresidueState) (_ : Bool) : NonresidueState :=
  if s.2.2.1 then s else
    if (liftCandidates s).tail.isEmpty then (s.1, s.2.1, true, s.2.2.2)
    else (s.1, s.2.1, false, ((liftCandidates s).headD []).take s.2.1.length)

/-- Stopping is absorbing, so padding the iteration budget is harmless. -/
theorem nonresidueStep_done (s : NonresidueState) (b : Bool) (hs : s.2.2.1 = true) :
    nonresidueStep s b = s := by simp [nonresidueStep, hs]

/-- Each step retains both external parameters and respects the original width cap. -/
theorem nonresidueStep_width (s : NonresidueState) (b : Bool) :
    (nonresidueStep s b).1 = s.1 ∧ (nonresidueStep s b).2.1 = s.2.1 ∧
    (nonresidueStep s b).2.2.2.length ≤ max s.2.2.2.length s.2.1.length := by
  unfold nonresidueStep
  split
  · exact ⟨rfl, rfl, le_max_left _ _⟩
  · split
    · exact ⟨rfl, rfl, le_max_left _ _⟩
    · exact ⟨rfl, rfl, (List.length_take_le _ _).trans (le_max_right _ _)⟩

/-- The complete loop retains metadata and never exceeds the initial maximum width. -/
theorem fold_nonresidueStep_width (l : BitStr) (s : NonresidueState) :
    (l.foldl nonresidueStep s).1 = s.1 ∧ (l.foldl nonresidueStep s).2.1 = s.2.1 ∧
    (l.foldl nonresidueStep s).2.2.2.length ≤ max s.2.2.2.length s.2.1.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, le_max_left _ _⟩
  | cons b l ih =>
    obtain ⟨hq, hc, hf⟩ := nonresidueStep_width s b
    obtain ⟨hqi, hci, hfi⟩ := ih (nonresidueStep s b)
    refine ⟨hqi.trans hq, hci.trans hc, ?_⟩
    rw [hc] at hfi
    exact hfi.trans (max_le hf (le_max_right _ _))

noncomputable def isEmptyListProg : PolyTimeFun (List BitStr) Bool :=
  congr ((casesList (const true) (const false)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.isEmpty (by intro a; cases a <;> rfl)

noncomputable def liftCandidatesProg : PolyTimeFun NonresidueState (List BitStr) :=
  congr (BinaryQuotient.factorBitsProg.comp (dropLastBitsProg.comp
    (substitutePowerBitsProg.comp ((snd.comp (snd.comp snd)).pair fst))))
    liftCandidates (by intro s; rfl)

set_option maxHeartbeats 2000000 in
noncomputable def nonresidueStepProg : PolyTimeFun (NonresidueState × Bool) NonresidueState :=
  let q := fst.comp fst
  let cap := fst.comp (snd.comp fst)
  let done := fst.comp (snd.comp (snd.comp fst))
  let f := snd.comp (snd.comp (snd.comp fst))
  let candidates := liftCandidatesProg.comp fst
  congr (ite done fst (ite (isEmptyListProg.comp (PolyTimeFun.tail.comp candidates))
    (q.pair (cap.pair ((const true).pair f)))
    (q.pair (cap.pair ((const false).pair
      (take.comp (((PolyTimeFun.headD []).comp candidates).pair cap)))))))
    (fun s => nonresidueStep s.1 s.2) (by intro s; rfl)

theorem nonresidueStep_bounded : FoldBounded nonresidueStepProg (10 * X + 10) := by
  intro l s pre post _
  change esize (pre.foldl nonresidueStep s) ≤ _
  obtain ⟨hq, hc, hf⟩ := fold_nonresidueStep_width pre s
  have hsz := esize_bitStr_le (pre.foldl nonresidueStep s).2.2.2
  have hinit := length_le_esize_list s.2.2.2
  have hcap := length_le_esize_list s.2.1
  have hflag : esize (pre.foldl nonresidueStep s).2.2.1 ≤ 3 := by
    cases (pre.foldl nonresidueStep s).2.2.1 <;> decide
  have hs : esize s = esize s.1 + (esize s.2.1 +
    (esize s.2.2.1 + esize s.2.2.2 + 1) + 1) + 1 := rfl
  change esize (pre.foldl nonresidueStep s).1 + (esize (pre.foldl nonresidueStep s).2.1 +
    (esize (pre.foldl nonresidueStep s).2.2.1 + esize (pre.foldl nonresidueStep s).2.2.2 + 1) + 1) + 1 ≤ _
  rw [hq, hc]
  simp only [esize_prod, hs, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- Run the bounded lifting loop with explicitly supplied fuel and metadata. -/
noncomputable def nonresidueLoopProg : PolyTimeFun (BitStr × NonresidueState) NonresidueState :=
  foldl nonresidueStepProg (10 * X + 10) nonresidueStep_bounded

@[simp] theorem nonresidueLoopProg_apply (l : BitStr) (s : NonresidueState) :
    nonresidueLoopProg (l, s) = l.foldl nonresidueStep s := rfl

/-- The auxiliary root-lifting program initialized from the deterministic cyclotomic seed.
The initial seed degree supplies the iteration budget, and its full width supplies the cap. -/
noncomputable def nonresidueLiftStateProg : PolyTimeFun Unary NonresidueState :=
  let seed := cyclotomicSeedBitsProg
  nonresidueLoopProg.comp ((PolyTimeFun.tail.comp seed).pair
    (PolyTimeFun.tail.pair ((length.comp seed).pair ((const false).pair seed))))

/-- The retained binary polynomial from the bounded auxiliary construction. -/
noncomputable def nonresidueLiftBitsProg : PolyTimeFun Unary BitStr :=
  (snd.comp (snd.comp snd)).comp nonresidueLiftStateProg

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryPrimePowerLift -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Primitive-root progress and squarefreeness in auxiliary lifting -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Polynomial

/-- Odd prime powers remain nonzero over the binary field. -/
theorem oddPrimePower_cast_ne_zero (q s : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ((q ^ s : ℕ) : ZMod 2) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ (oddPrime_cast_ne_zero q hq hq2)

/-- Any root of a cyclotomic divisor has the prescribed primitive order. -/
theorem primitiveRoot_of_aeval_dvd_cyclotomic {F K : Type*} [Field F] [Field K]
    [Algebra F K] (f : Polynomial F) (n : ℕ) [NeZero (n : K)]
    (hd : f ∣ cyclotomic n F) (z : K) (hz : aeval z f = 0) : IsPrimitiveRoot z n := by
  have hroot : IsRoot (f.map (algebraMap F K)) z := by
    simpa only [IsRoot, eval_map, ← aeval_def] using hz
  have hdiv : f.map (algebraMap F K) ∣ cyclotomic n K := by
    simpa using Polynomial.map_dvd (algebraMap F K) hd
  exact isRoot_cyclotomic_iff.mp (hroot.dvd hdiv)

/-- Each factor chosen in a lift advances primitive prime-power order. -/
theorem lifted_root_primitive (f g : Polynomial (ZMod 2)) (q s : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hs : 0 < s) (hg : Irreducible g)
    (hf : f ∣ cyclotomic (q ^ s) (ZMod 2)) (hd : g ∣ f.comp (X ^ q)) :
    IsPrimitiveRoot (AdjoinRoot.root g) (q ^ (s + 1)) := by
  let : Fact (Irreducible g) := ⟨hg⟩
  let : NeZero ((q ^ s : ℕ) : ZMod 2) := ⟨oddPrimePower_cast_ne_zero q s hq hq2⟩
  let : NeZero ((q ^ s : ℕ) : AdjoinRoot g) :=
    NeZero.of_injective (algebraMap (ZMod 2) (AdjoinRoot g)).injective
  have hz : aeval (AdjoinRoot.root g ^ q) f = 0 := by
    have hroot : aeval (AdjoinRoot.root g) (f.comp (X ^ q)) = 0 := by
      simpa only [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] using hd
    simpa only [aeval_def, eval₂_comp, eval₂_pow, eval₂_X] using hroot
  exact primitiveRoot_of_prime_power_root _ q s hq hs
    (primitiveRoot_of_aeval_dvd_cyclotomic f (q ^ s) hf _ hz)

/-- The cyclotomic divisibility invariant passes to every chosen factor. -/
theorem lifted_factor_dvd_cyclotomic (f g : Polynomial (ZMod 2)) (q s : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hs : 0 < s) (hg : Irreducible g)
    (hf : f ∣ cyclotomic (q ^ s) (ZMod 2)) (hd : g ∣ f.comp (X ^ q)) :
    g ∣ cyclotomic (q ^ (s + 1)) (ZMod 2) := by
  let : Fact (Irreducible g) := ⟨hg⟩
  let : NeZero ((q ^ (s + 1) : ℕ) : ZMod 2) :=
    ⟨oddPrimePower_cast_ne_zero q (s + 1) hq hq2⟩
  let : NeZero ((q ^ (s + 1) : ℕ) : AdjoinRoot g) :=
    NeZero.of_injective (algebraMap (ZMod 2) (AdjoinRoot g)).injective
  have hp := lifted_root_primitive f g q s hq hq2 hs hg hf hd
  have hr := isRoot_cyclotomic_iff.mpr hp
  have hz : aeval (AdjoinRoot.root g) (cyclotomic (q ^ (s + 1)) (ZMod 2)) = 0 := by
    rw [aeval_def, ← eval_map, Polynomial.map_cyclotomic]
    exact hr
  simpa only [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] using hz

/-- Every substitution queried by the auxiliary loop is squarefree. -/
theorem squarefree_comp_power_of_dvd_cyclotomic (f : Polynomial (ZMod 2)) (q s : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hf : f ∣ cyclotomic (q ^ s) (ZMod 2)) :
    Squarefree (f.comp (X ^ q)) := by
  have hd := hf.trans (cyclotomic.dvd_X_pow_sub_one (q ^ s) (ZMod 2))
  have hc := map_dvd (compRingHom (X ^ q)) hd
  have hdiv : f.comp (X ^ q) ∣ X ^ (q ^ (s + 1)) - 1 := by
    simpa only [coe_compRingHom_apply, sub_comp, pow_comp, X_comp, one_comp,
      ← pow_mul, pow_succ'] using hc
  exact ((X_pow_sub_one_separable_iff.mpr
    (oddPrimePower_cast_ne_zero q (s + 1) hq hq2)).of_dvd hdiv).squarefree

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryQuotientTranslation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Translating binary polynomials in a supplied polynomial quotient -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun BinaryPolynomial Polynomial

/-- Horner translation by the represented element `a`. -/
def translateBits (p a : BitStr) : BitStr → List BitStr
  | [] => []
  | b :: bs => linearMulCarry p a (if b then oneBits p else zeroBits p) (translateBits p a bs)

@[simp] theorem length_translateBits (p a g : BitStr) :
    (translateBits p a g).length = g.length := by
  induction g <;> simp [translateBits, *]

/-- Translation bounds coefficient width on every raw input, irrespective of the root width. -/
theorem translateBits_width_le (p a g : BitStr) :
    ∀ c ∈ translateBits p a g, c.length ≤ p.length := by
  induction g with
  | nil => simp [translateBits]
  | cons b g ih =>
    apply linearMulCarry_width_le _ _ _ _ _ _ ih
    cases b <;> simp

/-- Correct-width translation preserves the quotient coefficient width. -/
theorem translateBits_width (p a g : BitStr) (ha : a.length = p.length) :
    ∀ c ∈ translateBits p a g, c.length = p.length := by
  induction g with
  | nil => simp [translateBits]
  | cons b g ih =>
    apply linearMulCarry_width _ _ _ _ ha _ ih
    cases b <;> simp

variable {R : Type*} [CommRing R] [CharP R 2] [Algebra (ZMod 2) R]

/-- The translation program substitutes `X+a` in the input binary polynomial. -/
theorem coeffPolynomial_translateBits (z : R) (p a g : BitStr) (hp : p ≠ [])
    (hz : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    coeffPolynomial z (translateBits p a g) =
      ((polyOfBits g).map (algebraMap (ZMod 2) R)).comp (X + C (evalBits z a)) := by
  induction g with
  | nil => simp [translateBits, polyOfBits]
  | cons b g ih =>
    rw [translateBits, coeffPolynomial_linearMulCarry z p a _ _ hz ha
      (by cases b <;> simp) (translateBits_width p a g ha), ih, polyOfBits_cons]
    cases b <;> simp [ofBool, evalBits_oneBits z p hp, Polynomial.map_add,
      Polynomial.map_mul, add_comp, mul_comp]

abbrev TranslateState := BitStr × BitStr × List BitStr

def translateStep (s : TranslateState) (b : Bool) : TranslateState :=
  (s.1, s.2.1, linearMulCarry s.1 s.2.1 (if b then oneBits s.1 else zeroBits s.1) s.2.2)

theorem fold_translateStep_shape (pre : BitStr) (p a : BitStr) (cs : List BitStr) :
    (pre.foldl translateStep (p, a, cs)).1 = p ∧
      (pre.foldl translateStep (p, a, cs)).2.1 = a ∧
      (pre.foldl translateStep (p, a, cs)).2.2.length = cs.length + pre.length := by
  induction pre generalizing cs with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | cons b pre ih =>
    have h := ih (linearMulCarry p a (if b then oneBits p else zeroBits p) cs)
    refine ⟨h.1, h.2.1, ?_⟩
    simpa only [List.foldl_cons, translateStep, length_linearMulCarry, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1 pre.length] using h.2.2

theorem fold_translateStep_width (pre : BitStr) (p a : BitStr) (cs : List BitStr) (N : ℕ)
    (hp : p.length ≤ N) (hc : ∀ c ∈ cs, c.length ≤ N) :
    ∀ c ∈ (pre.foldl translateStep (p, a, cs)).2.2, c.length ≤ N := by
  induction pre generalizing cs with
  | nil => exact hc
  | cons b pre ih =>
    apply ih
    apply linearMulCarry_width_le _ _ _ _ N _ hc
    cases b <;> simpa using hp

theorem fold_translateStep_eq (bs : BitStr) (p a : BitStr) (cs : List BitStr) :
    bs.foldl translateStep (p, a, cs) =
      (p, a, bs.foldl (fun acc b => linearMulCarry p a
        (if b then oneBits p else zeroBits p) acc) cs) := by
  induction bs generalizing cs with
  | nil => rfl
  | cons b bs ih => exact ih _

def translateStepProg : PolyTimeFun (TranslateState × Bool) TranslateState :=
  let p := fst.comp fst
  let a := fst.comp (snd.comp fst)
  let cs := snd.comp (snd.comp fst)
  congr (p.pair (a.pair (linearMulCarryProg.comp
    (p.pair (a.pair ((ite snd (oneBitsProg.comp p) (zeroBitsProg.comp p)).pair cs))))))
    (fun q => translateStep q.1 q.2) (by
      rintro ⟨⟨p, a, cs⟩, b⟩
      change (p, a, linearMulCarryProg (p, a, if b then oneBits p else zeroBits p, cs)) = _
      rw [linearMulCarryProg_apply]
      rfl)

theorem translateStep_bounded :
    FoldBounded translateStepProg (20 * X ^ 2 + 20 * X + 20) := by
  intro bs s pre post heq
  rcases s with ⟨p, a, cs⟩
  let N := esize (bs, p, a, cs)
  have hs : N = esize bs + esize p + esize a + esize cs + 3 := by simp [N, esize_prod]; omega
  have hp : p.length ≤ N := by have := length_le_esize_bitStr p; omega
  have hc : cs.length ≤ N := by have := length_le_esize_list cs; omega
  have hpre : pre.length ≤ N := by
    have := length_le_esize_list bs
    have he := congrArg List.length heq
    simp only [List.length_append] at he
    omega
  have hw : ∀ c ∈ cs, c.length ≤ N := by
    intro c hc'
    have h₁ := esize_mem_le hc'
    have h₂ := length_le_esize_bitStr c
    omega
  have hshape := fold_translateStep_shape pre p a cs
  have hsize := esize_coefficients_le _ N (fold_translateStep_width pre p a cs N hp hw)
  have hn : (pre.foldl translateStep (p, a, cs)).2.2.length ≤ 2 * N := by omega
  have hm := Nat.mul_le_mul_right (4 * N + 2) hn
  change esize (pre.foldl translateStep (p, a, cs)) ≤ _
  rw [esize_prod, esize_prod, hshape.1, hshape.2.1]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  change esize p + (esize a + esize (pre.foldl translateStep (p, a, cs)).2.2 + 1) + 1 ≤
    20 * N ^ 2 + 20 * N + 20
  nlinarith

/-- One globally polynomial-time binary polynomial translation program. -/
def translateBitsProg : PolyTimeFun (BitStr × BitStr × BitStr) (List BitStr) :=
  let scan := foldl translateStepProg (20 * X ^ 2 + 20 * X + 20) translateStep_bounded
  congr ((snd.comp snd).comp (scan.comp
    ((PolyTimeFun.reverse.comp (snd.comp snd)).pair (fst.pair ((fst.comp snd).pair (const []))))))
    (fun q => translateBits q.1 q.2.1 q.2.2) (by
      rintro ⟨p, a, bs⟩
      change (bs.reverse.foldl translateStep (p, a, [])).2.2 = _
      rw [fold_translateStep_eq, List.foldl_reverse]
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        dsimp only at ih ⊢
        simp only [List.foldr_cons, translateBits, ih])

@[simp] theorem translateBitsProg_apply (p a g : BitStr) :
    translateBitsProg (p, a, g) = translateBits p a g := rfl

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryPrimePowerBounds -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Finite-field bounds that certify auxiliary root-lifting termination -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Polynomial

/-- Canonical quotient coordinates determine the binary quotient cardinality. -/
theorem card_adjoinRoot_binary (f : Polynomial (ZMod 2)) (hf : f.Monic) :
    Nat.card (AdjoinRoot f) = 2 ^ f.natDegree := by
  rw [Nat.card_congr (BinaryQuotient.coordinateEquiv f hf).toEquiv]
  simp

/-- The primitive order of a binary root divides its field's multiplicative cardinality. -/
theorem primitive_root_order_dvd_card (f : Polynomial (ZMod 2)) (hf : f.Monic)
    (hi : Irreducible f) (n : ℕ) (hn : n ≠ 0)
    (hr : IsPrimitiveRoot (AdjoinRoot.root f) n) : n ∣ 2 ^ f.natDegree - 1 := by
  let : Fact (Irreducible f) := ⟨hi⟩
  let : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → ZMod 2) (BinaryQuotient.coordinateEquiv f hf).symm.toEquiv
  have hd := hr.dvd_of_pow_eq_one (Fintype.card (AdjoinRoot f) - 1)
    (FiniteField.pow_card_sub_one_eq_one _ (hr.ne_zero hn))
  simpa only [← Nat.card_eq_fintype_card, card_adjoinRoot_binary f hf] using hd

/-- An odd prime cannot be lifted more often than the auxiliary binary degree. -/
theorem prime_power_lift_bound (f : Polynomial (ZMod 2)) (hf : f.Monic)
    (hi : Irreducible f) (q s : ℕ) (hq : q.Prime)
    (hr : IsPrimitiveRoot (AdjoinRoot.root f) (q ^ s)) : s ≤ f.natDegree := by
  have hd := primitive_root_order_dvd_card f hf hi (q ^ s) (pow_ne_zero _ hq.ne_zero) hr
  have hpos : 0 < 2 ^ f.natDegree - 1 := by
    have hx : 1 < 2 ^ f.natDegree := one_lt_pow₀ (by decide) hi.natDegree_pos.ne'
    omega
  have hle := Nat.le_of_dvd hpos hd
  have hq2 : 2 ≤ q := hq.two_le
  have hp : 2 ^ s ≤ q ^ s := Nat.pow_le_pow_left hq2 s
  have hlt : 2 ^ s < 2 ^ f.natDegree := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt |>.le

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryKummerComposition -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Irreducibility of the flat odd-prime-power extension -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Polynomial IntermediateField

/-- A nonresidue at the specified quotient root suffices for every odd-prime-power
composition, through the canonical isomorphism with any other simple root field. -/
theorem irreducible_comp_prime_pow_of_nonresidue {F : Type*} [Field F]
    (f : Polynomial F) (hf : f.Monic) (hi : Irreducible f)
    (q s : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f) :
    Irreducible (f.comp (X ^ (q ^ s))) := by
  apply irreducible_comp hf (monic_X.pow (q ^ s)) hi
  intro E _ _ x hx
  subst f
  have hxi : IsIntegral F x := minpoly.ne_zero_iff.mp hi.ne_zero
  let e := adjoinRootEquivAdjoin F hxi
  have hgen : ∀ b : F⟮x⟯, b ^ q ≠ AdjoinSimple.gen F x := by
    intro b hb
    apply hn (e.symm b)
    rw [← map_pow, hb]
    exact adjoinRootEquivAdjoin_symm_apply_gen F hxi
  simpa only [Polynomial.map_pow, map_X] using
    X_pow_sub_C_irreducible_of_prime_pow hq hq2 s hgen

/-- The next substitution is reducible only if the current root is a residue. -/
theorem residue_of_not_irreducible_comp {F : Type*} [Field F]
    (f : Polynomial F) (hf : f.Monic) (hi : Irreducible f)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hred : ¬ Irreducible (f.comp (X ^ q))) :
    ∃ b : AdjoinRoot f, b ^ q = AdjoinRoot.root f := by
  by_contra h
  have hn : ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f := by simpa using h
  apply hred
  simpa only [pow_one] using irreducible_comp_prime_pow_of_nonresidue f hf hi q 1 hq hq2 hn

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryNonresidueCorrectness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Correctness of the bounded odd-prime auxiliary construction -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Polynomial

/-- The executable loop's invariant, including the primitive-order progress counter. -/
structure NonresidueInvariant (q m i : ℕ) (s : NonresidueState) : Prop where
  exponent : s.1.length + 1 = q
  cap : s.2.1.length = m + 1
  canonical : s.2.2.2.getLastD false = true
  irreducible : Irreducible (polyOfBits s.2.2.2)
  degree : (polyOfBits s.2.2.2).natDegree = m
  stopped : s.2.2.1 = true →
    ∀ b : AdjoinRoot (polyOfBits s.2.2.2), b ^ q ≠ AdjoinRoot.root (polyOfBits s.2.2.2)
  running : s.2.2.1 = false → polyOfBits s.2.2.2 ∣ cyclotomic (q ^ (i + 1)) (ZMod 2)

/-- The exact specification of the factorization query made by a valid running state. -/
theorem liftCandidates_spec (q m i : ℕ) (s : NonresidueState)
    (hq : q.Prime) (hq2 : q ≠ 2) (hv : NonresidueInvariant q m i s)
    (hd : s.2.2.1 = false) :
    liftCandidates s ≠ [] ∧
    ((liftCandidates s).map polyOfBits).prod = (polyOfBits s.2.2.2).comp (X ^ q) ∧
    (∀ b ∈ liftCandidates s, b.getLastD false = true ∧
      (polyOfBits b).Monic ∧ Irreducible (polyOfBits b)) ∧
    ((liftCandidates s).tail.isEmpty = true ↔
      Irreducible ((polyOfBits s.2.2.2).comp (X ^ q))) := by
  let a := substitutePowerBits s.2.2.2 s.1
  have he : polyOfBits a = (polyOfBits s.2.2.2).comp (X ^ q) := by
    rw [polyOfBits_substitutePowerBits, hv.exponent]
  have hm := (monic_polyOfBits_of_getLast _ hv.canonical).comp (monic_X.pow q)
    (by simpa using hq.ne_zero)
  have hcan : a.getLastD false = true := by
    rcases normalizeBits_getLast (s.2.2.2.flatMap
      (fun b => b :: List.replicate s.1.length false)) with hn | hn
    · change a = [] at hn
      have hzero : polyOfBits a = 0 := by rw [hn]; simp [polyOfBits]
      rw [he] at hzero
      exact (hm.ne_zero hzero).elim
    · exact hn
  have hp : 0 < (polyOfBits a).natDegree := by
    rw [he, natDegree_comp, natDegree_X_pow]
    exact Nat.mul_pos hv.irreducible.natDegree_pos hq.pos
  have hs : Squarefree (polyOfBits a) := by
    rw [he]
    exact squarefree_comp_power_of_dvd_cyclotomic _ q (i + 1) hq hq2 (hv.running hd)
  refine ⟨BinaryQuotient.factor_dropLast_ne_nil a hcan hp hs, ?_,
    BinaryQuotient.factor_dropLast_factors a hcan hp hs, ?_⟩
  · exact (BinaryQuotient.factor_dropLast_prod a hcan hp hs).trans he
  · rw [← he]
    exact BinaryQuotient.factor_dropLast_tail_isEmpty_iff a hcan hp hs

/-- On a nonterminal query, the selected factor has precisely the seed degree. -/
theorem liftCandidates_degree (q m i : ℕ) (s : NonresidueState)
    (hq : q.Prime) (hq2 : q ≠ 2) (hv : NonresidueInvariant q m i s)
    (hd : s.2.2.1 = false) (ht : (liftCandidates s).tail.isEmpty = false) :
    ∀ b ∈ liftCandidates s, (polyOfBits b).natDegree = m := by
  let f := polyOfBits s.2.2.2
  have hf : f.Monic := monic_polyOfBits_of_getLast _ hv.canonical
  have hi : Irreducible f := hv.irreducible
  let : Fact (Irreducible f) := ⟨hi⟩
  let : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → ZMod 2) (BinaryQuotient.coordinateEquiv f hf).symm.toEquiv
  have hs := liftCandidates_spec q m i s hq hq2 hv hd
  have hred : ¬ Irreducible (f.comp (X ^ q)) := by
    intro h
    have htrue := hs.2.2.2.mpr h
    rw [ht] at htrue
    contradiction
  obtain ⟨z, hz⟩ := residue_of_not_irreducible_comp f hf hi q hq hq2 hred
  let : NeZero ((q ^ (i + 1) : ℕ) : ZMod 2) :=
    ⟨oddPrimePower_cast_ne_zero q (i + 1) hq hq2⟩
  let : NeZero ((q ^ (i + 1) : ℕ) : AdjoinRoot f) :=
    NeZero.of_injective (algebraMap (ZMod 2) (AdjoinRoot f)).injective
  have hr : IsPrimitiveRoot (AdjoinRoot.root f) (q ^ (i + 1)) :=
    primitiveRoot_of_aeval_dvd_cyclotomic f _ (hv.running hd) _ (by simp)
  have hcard : Fintype.card (AdjoinRoot f) = Nat.card (ZMod 2) ^ f.natDegree := by
    rw [← Nat.card_eq_fintype_card, card_adjoinRoot_binary f hf]
    simp
  have hqdiv : q ∣ Fintype.card (AdjoinRoot f) - 1 := by
    have hpdiv := primitive_root_order_dvd_card f hf hi (q ^ (i + 1))
      (pow_ne_zero _ hq.ne_zero) hr
    have hdq := (dvd_pow_self q (by omega : i + 1 ≠ 0)).trans hpdiv
    simpa only [← Nat.card_eq_fintype_card, card_adjoinRoot_binary f hf] using hdq
  intro b hb
  have hbdiv : polyOfBits b ∣ f.comp (X ^ q) := by
    rw [← hs.2.1]
    exact List.dvd_prod (List.mem_map.mpr ⟨b, hb, rfl⟩)
  exact (residue_factor_natDegree f (polyOfBits b) hf hi (hs.2.2.1 b hb).2.2
    hcard (AdjoinRoot.root f) z (by simp) (hr.ne_zero (pow_ne_zero _ hq.ne_zero))
    q hqdiv hz hbdiv).trans hv.degree

set_option maxHeartbeats 1000000 in
/-- Every executable step either certifies a nonresidue or advances primitive order. -/
theorem nonresidueStep_invariant (q m i : ℕ) (s : NonresidueState) (b : Bool)
    (hq : q.Prime) (hq2 : q ≠ 2) (hv : NonresidueInvariant q m i s) :
    NonresidueInvariant q m (i + 1) (nonresidueStep s b) := by
  cases hd : s.2.2.1 with
  | true =>
    rw [nonresidueStep_done s b hd]
    exact ⟨hv.exponent, hv.cap, hv.canonical, hv.irreducible, hv.degree,
      hv.stopped, by intro h; rw [hd] at h; contradiction⟩
  | false =>
    have hs := liftCandidates_spec q m i s hq hq2 hv hd
    cases ht : (liftCandidates s).tail.isEmpty with
    | true =>
      have he : nonresidueStep s b = (s.1, s.2.1, true, s.2.2.2) := by
        simp [nonresidueStep, hd, ht]
      rw [he]
      refine ⟨hv.exponent, hv.cap, hv.canonical, hv.irreducible, hv.degree, ?_,
        by intro h; contradiction⟩
      intro _
      let f := polyOfBits s.2.2.2
      let : Fact (Irreducible f) := ⟨hv.irreducible⟩
      let : Module.Finite (ZMod 2) (AdjoinRoot f) :=
        (AdjoinRoot.powerBasis hv.irreducible.ne_zero).finite
      exact nonresidue_of_irreducible_comp f (monic_polyOfBits_of_getLast _ hv.canonical)
        (AdjoinRoot.powerBasis hv.irreducible.ne_zero).finrank hv.irreducible.natDegree_pos
        q hq.one_lt (AdjoinRoot.root f) (by simp) (hs.2.2.2.mp ht)
    | false =>
      let a := (liftCandidates s).headD []
      have ha : a ∈ liftCandidates s := by
        cases hl : liftCandidates s with
        | nil => exact (hs.1 hl).elim
        | cons c l => simp [a, hl]
      have hac := hs.2.2.1 a ha
      have had := liftCandidates_degree q m i s hq hq2 hv hd ht a ha
      have hal : a.length = m + 1 := by
        rw [← natDegree_add_one_of_getLast a hac.1, had]
      have htake : a.take s.2.1.length = a := by
        apply List.take_of_length_le
        rw [hal, hv.cap]
      have he : nonresidueStep s b = (s.1, s.2.1, false, a) := by
        simp only [nonresidueStep, hd, ht, Bool.false_eq_true, if_false]
        change (s.1, s.2.1, false, a.take s.2.1.length) = (s.1, s.2.1, false, a)
        rw [htake]
      rw [he]
      refine ⟨hv.exponent, hv.cap, hac.1, hac.2.2, had, by intro h; contradiction, ?_⟩
      intro _
      apply lifted_factor_dvd_cyclotomic _ _ q (i + 1) hq hq2 (by omega) hac.2.2
        (hv.running hd)
      rw [← hs.2.1]
      exact List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- The bounded loop preserves its invariant with one progress count per fuel bit. -/
theorem fold_nonresidueStep_invariant (l : BitStr) (q m i : ℕ) (s : NonresidueState)
    (hq : q.Prime) (hq2 : q ≠ 2) (hv : NonresidueInvariant q m i s) :
    NonresidueInvariant q m (i + l.length) (l.foldl nonresidueStep s) := by
  induction l generalizing i s with
  | nil => simpa using hv
  | cons b l ih =>
    have h := ih (i + 1) (nonresidueStep s b)
      (nonresidueStep_invariant q m i s b hq hq2 hv)
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 l.length] using h

/-- A valid state cannot still be running after the seed-degree budget is exhausted. -/
theorem nonresidueInvariant_stopped (q m i : ℕ) (s : NonresidueState)
    (hq : q.Prime) (hq2 : q ≠ 2) (hv : NonresidueInvariant q m i s) (hi : m ≤ i) :
    s.2.2.1 = true := by
  by_contra hd
  have hd' : s.2.2.1 = false := Bool.eq_false_iff.mpr hd
  let f := polyOfBits s.2.2.2
  have hf : f.Monic := monic_polyOfBits_of_getLast _ hv.canonical
  let : Fact (Irreducible f) := ⟨hv.irreducible⟩
  let : NeZero ((q ^ (i + 1) : ℕ) : ZMod 2) :=
    ⟨oddPrimePower_cast_ne_zero q (i + 1) hq hq2⟩
  let : NeZero ((q ^ (i + 1) : ℕ) : AdjoinRoot f) :=
    NeZero.of_injective (algebraMap (ZMod 2) (AdjoinRoot f)).injective
  have hr : IsPrimitiveRoot (AdjoinRoot.root f) (q ^ (i + 1)) :=
    primitiveRoot_of_aeval_dvd_cyclotomic f _ (hv.running hd') _ (by simp)
  have hb := prime_power_lift_bound f hf hv.irreducible q (i + 1) hq hr
  change i + 1 ≤ (polyOfBits s.2.2.2).natDegree at hb
  rw [hv.degree] at hb
  omega

/-- The initial seed uses exactly its degree plus one coefficients. -/
theorem cyclotomicSeedBits_canonical (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (cyclotomicSeedBits (unary q)).getLastD false = true := by
  have hi := (cyclotomicSeedBits_correct q hq hq2).2.1
  cases hl : BinaryQuotient.factorBitsProg (cyclotomicLowerBits (unary q)) with
  | nil =>
    have he : cyclotomicSeedBits (unary q) = [] := by unfold cyclotomicSeedBits; rw [hl]; rfl
    exact (hi.ne_zero (by rw [he]; simp [polyOfBits])).elim
  | cons a l =>
    have hcan := BinaryQuotient.factorBitsProg_canonical (cyclotomicLowerBits (unary q))
      a (by rw [hl]; exact List.mem_cons_self)
    have he : cyclotomicSeedBits (unary q) = a := by unfold cyclotomicSeedBits; rw [hl]; rfl
    rw [he] at hi ⊢
    rcases hcan with hn | hn
    · exact (hi.ne_zero (by rw [hn]; simp [polyOfBits])).elim
    · exact hn

/-- Explicit execution of the seed-initialized auxiliary loop. -/
theorem nonresidueLiftStateProg_apply (u : Unary) :
    nonresidueLiftStateProg u = (cyclotomicSeedBits u).tail.foldl nonresidueStep
      (u.tail, unary (cyclotomicSeedBits u).length, false, cyclotomicSeedBits u) := by
  simp only [nonresidueLiftStateProg, Cost.PolyTimeFun.comp_apply,
    Cost.PolyTimeFun.pair_apply, Cost.PolyTimeFun.tail_apply,
    Cost.PolyTimeFun.length_apply, Cost.PolyTimeFun.const_apply,
    cyclotomicSeedBitsProg_apply, nonresidueLoopProg_apply]

/-- The polynomial-time auxiliary constructor returns a monic irreducible polynomial
of the seed degree whose specified root is an odd-prime nonresidue. -/
theorem nonresidueLiftBitsProg_correct (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    let f := polyOfBits (nonresidueLiftBitsProg (unary q))
    (nonresidueLiftBitsProg (unary q)).getLastD false = true ∧
    f.Monic ∧ Irreducible f ∧
    f.natDegree = (polyOfBits (cyclotomicSeedBits (unary q))).natDegree ∧
    ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f := by
  let a := cyclotomicSeedBits (unary q)
  let m := (polyOfBits a).natDegree
  let s : NonresidueState := ((unary q).tail, unary a.length, false, a)
  have ha := cyclotomicSeedBits_canonical q hq hq2
  have hc := cyclotomicSeedBits_correct q hq hq2
  have hlen : a.length = m + 1 := (natDegree_add_one_of_getLast a ha).symm
  have hv : NonresidueInvariant q m 0 s := by
    refine ⟨?_, ?_, ha, hc.2.1, rfl, by intro h; contradiction, ?_⟩
    · change (unary q).tail.length + 1 = q
      rw [List.length_tail, length_unary]
      exact Nat.sub_add_cancel hq.one_le
    · change (unary a.length).length = m + 1
      rw [length_unary, hlen]
    · intro _
      simpa only [Nat.zero_add, pow_one] using hc.2.2
  have hvf := fold_nonresidueStep_invariant a.tail q m 0 s hq hq2 hv
  have hbudget : a.tail.length = m := by rw [List.length_tail, hlen]; omega
  have hdone := nonresidueInvariant_stopped q m (0 + a.tail.length)
    (a.tail.foldl nonresidueStep s) hq hq2 hvf (by omega)
  have hout : nonresidueLiftBitsProg (unary q) =
      (a.tail.foldl nonresidueStep s).2.2.2 := by
    simp only [nonresidueLiftBitsProg, Cost.PolyTimeFun.comp_apply,
      Cost.PolyTimeFun.snd_apply, nonresidueLiftStateProg_apply]
    rfl
  dsimp only
  rw [hout]
  exact ⟨hvf.canonical, monic_polyOfBits_of_getLast _ hvf.canonical,
    hvf.irreducible, hvf.degree, hvf.stopped hdone⟩

/-- The auxiliary degree is exactly the multiplicative order of two modulo the prime. -/
theorem nonresidueLiftBits_order (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    orderOf (2 : ZMod q) = (polyOfBits (nonresidueLiftBitsProg (unary q))).natDegree := by
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  rw [(nonresidueLiftBitsProg_correct q hq hq2).2.2.2.1,
    cyclotomicSeedBits_natDegree q hq hq2 hcop, ← orderOf_units, ZMod.coe_unitOfCoprime]
  simp

/-- The auxiliary degree is coprime to the requested odd prime. -/
theorem nonresidueLiftBits_degree_coprime (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    q.Coprime (polyOfBits (nonresidueLiftBitsProg (unary q))).natDegree := by
  rw [(nonresidueLiftBitsProg_correct q hq hq2).2.2.2.1]
  exact (cyclotomicSeedBits_degree_coprime q hq hq2).symm

end MIPRE.LowDegree.BinaryPolynomial

end


