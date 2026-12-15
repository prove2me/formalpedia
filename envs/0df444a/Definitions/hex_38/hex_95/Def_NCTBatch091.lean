-- Prove2me | Definitions.hex_38.hex_95.Def_NCTBatch091
-- name    : NCTBatch091
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:31.335735+00:00
-- url     : https://prove2.me/theorems/38959a6f-1b71-502e-a08c-1aa7e2f7a7c8
-- title:
--   Unary arithmetic for finite field degrees
-- statement:
--   The arithmetic on unary integers tests primality and the degree constraints used to construct finite fields. Its explicit resource bounds allow the routines to be used inside the verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/BinaryDegreeDecomposition.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.UnaryDegreeArithmetic, MIPRE.Foundations.LowDegree.UnaryPrimality, MIPRE.Foundations.LowDegree.UnaryPrimePower.

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_27.hex_af.Def_NCTBatch029

/- MIPRE.Foundations.LowDegree.UnaryDegreeArithmetic -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Polynomial-time unary arithmetic for degree decomposition -/

noncomputable section

namespace MIPRE.LowDegree.DegreeArithmetic

open Cost Cost.PolyTimeFun Polynomial

/-- A list emptiness test, uniform in its element encoding. -/
def isEmptyProg {α : Type*} [SizedEncoding α] : PolyTimeFun (List α) Bool :=
  congr ((casesList (const true) (const false)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.isEmpty (by intro a; cases a <;> rfl)

@[simp] theorem isEmptyProg_apply {α : Type*} [SizedEncoding α] (a : List α) :
    isEmptyProg a = a.isEmpty := rfl

/-- Compare unary integers by removing the second length from the first. -/
def leUnaryProg : PolyTimeFun (Unary × Unary) Bool :=
  congr (isEmptyProg.comp drop) (fun q => decide (q.1.length ≤ q.2.length)) (by
    rintro ⟨u, v⟩
    change (u.drop v.length).isEmpty = decide (u.length ≤ v.length)
    apply Bool.eq_iff_iff.mpr
    simp)

@[simp] theorem leUnaryProg_apply (u v : Unary) :
    leUnaryProg (u, v) = decide (u.length ≤ v.length) := rfl

/-- Exact equality of unary values. -/
def eqUnaryProg : PolyTimeFun (Unary × Unary) Bool :=
  congr (ite leUnaryProg (leUnaryProg.comp (snd.pair fst)) (const false))
    (fun q => decide (q.1.length = q.2.length)) (by
      rintro ⟨u, v⟩
      change (if decide (u.length ≤ v.length) then decide (v.length ≤ u.length) else false) = _
      by_cases h : u.length ≤ v.length <;> simp [Nat.le_antisymm_iff, h])

@[simp] theorem eqUnaryProg_apply (u v : Unary) :
    eqUnaryProg (u, v) = decide (u.length = v.length) := rfl

abbrev ModState := Unary × Unary

/-- Increment the remainder and reset it when the modulus is reached. -/
def modStep (s : ModState) : ModState :=
  (s.1, if s.2.length + 1 = s.1.length then [] else () :: s.2)

def modStepProg : PolyTimeFun (ModState × Unit) ModState :=
  let d := fst.comp fst
  let r := snd.comp fst
  d.pair (ite (eqUnaryProg.comp ((cons (const ()) r).pair d)) (const []) (cons (const ()) r))

theorem modStepProg_apply (s : ModState) (x : Unit) : modStepProg (s, x) = modStep s := by
  rcases s with ⟨d, r⟩
  change (d, if decide ((() :: r).length = d.length) then [] else () :: r) = _
  simp only [List.length_cons, decide_eq_true_eq, modStep]

theorem modStep_growth (s : ModState) (x : Unit) :
    esize (modStepProg (s, x)) ≤ esize s + (2 : Polynomial ℕ).eval (esize x) := by
  rw [modStepProg_apply]
  rcases s with ⟨d, r⟩
  simp only [modStep]
  split <;> simp only [esize_prod, esize_list_cons, esize_list_nil, eval_ofNat, show esize () = 1 from rfl] <;> omega

/-- One counter step advances a canonical remainder by one modulo the divisor. -/
theorem modStep_mod (d : Unary) (n : ℕ) :
    modStep (d, unary (n % d.length)) = (d, unary ((n + 1) % d.length)) := by
  have hm : (n % d.length + 1) % d.length = (n + 1) % d.length := by
    simp [Nat.add_mod]
  by_cases hd : d.length = 0
  · simp [modStep, hd, unary, List.replicate_succ]
  · have hlt := Nat.mod_lt n (Nat.pos_of_ne_zero hd)
    by_cases he : n % d.length + 1 = d.length
    · have hz : (n + 1) % d.length = 0 := by rw [← hm, he, Nat.mod_self]
      simp [modStep, he, hz, unary]
    · have hsmall : n % d.length + 1 < d.length := by omega
      have hh : (n + 1) % d.length = n % d.length + 1 := by rw [← hm, Nat.mod_eq_of_lt hsmall]
      simp [modStep, he, hh, unary, List.replicate_succ]

theorem iterate_modStep (d : Unary) (n : ℕ) :
    modStep^[n] (d, []) = (d, unary (n % d.length)) := by
  induction n with
  | zero => simp [unary]
  | succ n ih => rw [Function.iterate_succ_apply', ih, modStep_mod]

theorem fold_modStep (u : Unary) (s : ModState) :
    u.foldl (fun s _ => modStep s) s = modStep^[u.length] s := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

/-- A globally polynomial-time unary remainder program, including divisor zero. -/
def modUnaryProg : PolyTimeFun (Unary × Unary) Unary :=
  let scan := foldlAdd modStepProg 2 modStep_growth
  congr (snd.comp (scan.comp (fst.pair (snd.pair (const [])))))
    (fun q => unary (q.1.length % q.2.length)) (by
      rintro ⟨u, d⟩
      have hs : modStepProg.step = fun s _ => modStep s := by
        funext s x
        exact modStepProg_apply s x
      change (u.foldl modStepProg.step (d, [])).2 = _
      rw [hs, fold_modStep, iterate_modStep])

@[simp] theorem modUnaryProg_apply (u d : Unary) :
    modUnaryProg (u, d) = unary (u.length % d.length) := rfl

/-- A divisibility test on two unary values. -/
def dvdUnaryProg : PolyTimeFun (Unary × Unary) Bool :=
  congr (isEmptyProg.comp (modUnaryProg.comp (snd.pair fst)))
    (fun q => decide (q.1.length ∣ q.2.length)) (by
      rintro ⟨d, u⟩
      change (unary (u.length % d.length)).isEmpty = decide (d.length ∣ u.length)
      apply Bool.eq_iff_iff.mpr
      simp [unary, Nat.dvd_iff_mod_eq_zero])

@[simp] theorem dvdUnaryProg_apply (d u : Unary) :
    dvdUnaryProg (d, u) = decide (d.length ∣ u.length) := rfl

theorem iterate_tail_size (n : ℕ) (u : Unary) :
    esize (((tail : PolyTimeFun Unary Unary) : Unary → Unary)^[n] u) ≤ X.eval (esize u) := by
  rw [eval_X]
  change esize (List.tail^[n] u) ≤ esize u
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (ih u.tail).trans (esize_tail_le u)

/-- Enumerate unary values from the input down through zero, without duplicates. -/
def descendingUnary (u : Unary) : List Unary := recordIterates List.tail (() :: u) u

/-- Every bounded candidate degree can be printed in polynomial time. -/
def descendingUnaryProg : PolyTimeFun Unary (List Unary) :=
  (recordIteratesProg tail X iterate_tail_size).comp ((cons (const ()) (PolyTimeFun.id _)).pair (PolyTimeFun.id _))

@[simp] theorem descendingUnaryProg_apply (u : Unary) : descendingUnaryProg u = descendingUnary u := rfl

/-- The enumeration consists exactly of the successive suffixes. -/
theorem descendingUnary_eq (u : Unary) :
    descendingUnary u = List.ofFn (fun i : Fin (u.length + 1) => u.drop i) := by
  simp [descendingUnary, recordIterates, List.tail_iterate]

/-- A unary value occurs in the descending enumeration exactly when it is bounded by the input. -/
theorem mem_descendingUnary_iff (u d : Unary) : d ∈ descendingUnary u ↔ d.length ≤ u.length := by
  rw [descendingUnary_eq, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro h
    refine ⟨⟨u.length - d.length, by omega⟩, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_drop]
      omega
    · intro i hi hj
      exact Subsingleton.elim _ _

/-- Every unary encoding has exact size linear in its value. -/
theorem esize_unary_list (u : Unary) : esize u = 2 * u.length + 1 := by
  rw [← unary_length u, esize_unary, length_unary]

abbrev MultiplyState := Unary × Unary

def multiplyStep (s : MultiplyState) (_ : Unit) : MultiplyState := (s.1, s.1 ++ s.2)

theorem fold_multiplyStep (pre v acc : Unary) :
    (pre.foldl multiplyStep (v, acc)).1 = v ∧
      (pre.foldl multiplyStep (v, acc)).2.length = acc.length + pre.length * v.length := by
  induction pre generalizing acc with
  | nil => exact ⟨rfl, by simp⟩
  | cons x pre ih =>
    have h := ih (v ++ acc)
    refine ⟨h.1, ?_⟩
    simpa only [List.foldl_cons, multiplyStep, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h.2

def multiplyStepProg : PolyTimeFun (MultiplyState × Unit) MultiplyState :=
  (fst.comp fst).pair (append.comp ((fst.comp fst).pair (snd.comp fst)))

theorem multiplyStep_bounded : FoldBounded multiplyStepProg (10 * X ^ 2 + 10 * X + 10) := by
  intro u s pre post heq
  rcases s with ⟨v, acc⟩
  let N := esize (u, v, acc)
  have hs : N = esize u + esize v + esize acc + 2 := by simp [N, esize_prod]; omega
  have hv : v.length ≤ N := by have := length_le_esize_list v; omega
  have ha : acc.length ≤ N := by have := length_le_esize_list acc; omega
  have hp : pre.length ≤ N := by
    have := length_le_esize_list u
    have h := congrArg List.length heq
    simp only [List.length_append] at h
    omega
  have h := fold_multiplyStep pre v acc
  have hm := Nat.mul_le_mul hp hv
  change esize (pre.foldl multiplyStep (v, acc)) ≤ _
  rw [esize_prod, h.1, esize_unary_list (pre.foldl multiplyStep (v, acc)).2, h.2]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  change esize v + (2 * (acc.length + pre.length * v.length) + 1) + 1 ≤
    10 * N ^ 2 + 10 * N + 10
  nlinarith

/-- Unary multiplication has a global quadratic-size fold implementation. -/
def mulUnaryProg : PolyTimeFun (Unary × Unary) Unary :=
  let scan := foldl multiplyStepProg (10 * X ^ 2 + 10 * X + 10) multiplyStep_bounded
  congr (snd.comp (scan.comp (fst.pair (snd.pair (const [])))))
    (fun q => unary (q.1.length * q.2.length)) (by
      rintro ⟨u, v⟩
      change (u.foldl multiplyStep (v, [])).2 = _
      rw [← unary_length (u.foldl multiplyStep (v, [])).2, (fold_multiplyStep u v []).2]
      simp)

@[simp] theorem mulUnaryProg_apply (u v : Unary) :
    mulUnaryProg (u, v) = unary (u.length * v.length) := rfl

end MIPRE.LowDegree.DegreeArithmetic

end

end

/- MIPRE.Foundations.LowDegree.UnaryPrimality -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Polynomial-time trial primality for unary degree parameters -/

noncomputable section

namespace MIPRE.LowDegree.DegreeArithmetic

open Cost Cost.PolyTimeFun Polynomial

theorem tail_empty_iff (u : Unary) : u.tail.isEmpty = true ↔ u.length ≤ 1 := by
  rw [List.isEmpty_iff_length_eq_zero, List.length_tail, Nat.sub_eq_zero_iff_le]

/-- Ignore candidate divisors zero and one, and reject every other actual divisor. -/
def trialCheck (q d : Unary) : Bool := decide (d.length ≤ 1 ∨ ¬d.length ∣ q.length)

def trialCheckProg : PolyTimeFun (Unary × Unary) Bool :=
  congr (ite (isEmptyProg.comp (tail.comp snd)) (const true)
    (ite (dvdUnaryProg.comp (snd.pair fst)) (const false) (const true)))
    (fun s => trialCheck s.1 s.2) (by
      rintro ⟨q, d⟩
      change (if d.tail.isEmpty then true else if decide (d.length ∣ q.length) then false else true) = _
      by_cases hd : d.length ≤ 1
      · have he := (tail_empty_iff d).mpr hd
        simp [he, trialCheck, hd]
      · have he : d.tail.isEmpty = false := Bool.eq_false_iff.mpr (fun h => hd ((tail_empty_iff d).mp h))
        simp [he, trialCheck, hd])

abbrev PrimeState := Unary × Bool

def primeStep (s : PrimeState) (d : Unary) : PrimeState :=
  (s.1, s.2 && trialCheck s.1 d)

theorem fold_primeStep (ds : List Unary) (q : Unary) (b : Bool) :
    ds.foldl primeStep (q, b) = (q, b && ds.all (trialCheck q)) := by
  induction ds generalizing b with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons]
    change ds.foldl primeStep (q, b && trialCheck q d) = _
    rw [ih, List.all_cons, Bool.and_assoc]

def primeStepProg : PolyTimeFun (PrimeState × Unary) PrimeState :=
  let q := fst.comp fst
  congr (q.pair (ite (snd.comp fst) (trialCheckProg.comp (q.pair snd)) (const false)))
    (fun s => primeStep s.1 s.2) (by
      rintro ⟨⟨q, b⟩, d⟩
      cases b <;> rfl)

theorem primeStep_growth (s : PrimeState) (d : Unary) :
    esize (primeStepProg (s, d)) ≤ esize s + (2 : Polynomial ℕ).eval (esize d) := by
  rcases s with ⟨q, b⟩
  change esize (q, b && trialCheck q d) ≤ _
  have hb : esize (b && trialCheck q d) ≤ 3 := by cases b && trialCheck q d <;> decide
  have hb₀ : 1 ≤ esize b := by cases b <;> decide
  simp only [esize_prod, eval_ofNat]
  omega

def allTrialsProg : PolyTimeFun (List Unary × Unary) Bool :=
  let scan := foldlAdd primeStepProg 2 primeStep_growth
  congr (snd.comp (scan.comp (fst.pair (snd.pair (const true)))))
    (fun s => s.1.all (trialCheck s.2)) (by
      rintro ⟨ds, q⟩
      change (ds.foldl primeStep (q, true)).2 = _
      rw [fold_primeStep]
      rfl)

/-- The raw trial-division predicate. -/
def primeUnary (q : Unary) : Bool :=
  if q.tail.isEmpty then false else (descendingUnary q.tail).all (trialCheck q)

/-- Trial division through all smaller unary candidates is exactly primality. -/
theorem primeUnary_eq (q : Unary) : primeUnary q = decide q.length.Prime := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Nat.prime_def_lt']
  unfold primeUnary
  by_cases hq : q.length ≤ 1
  · have he : q.tail.isEmpty = true := (tail_empty_iff q).mpr hq
    simp [he]
    omega
  · have he : q.tail.isEmpty = false := by
      exact Bool.eq_false_iff.mpr (fun h => hq ((tail_empty_iff q).mp h))
    simp only [he, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, trialCheck, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      intro m hm hmq
      have hd : unary m ∈ descendingUnary q.tail :=
        (mem_descendingUnary_iff _ _).mpr (by simp; omega)
      have hh := h (unary m) hd
      simp only [length_unary] at hh
      exact hh.resolve_left (by omega)
    · rintro ⟨hq₂, h⟩ d hd
      have hlt := (mem_descendingUnary_iff _ _).mp hd
      simp only [List.length_tail] at hlt
      by_cases hd₁ : d.length ≤ 1
      · exact Or.inl hd₁
      · exact Or.inr (h d.length (by omega) (by omega))

/-- One polynomial-time primality program on every unary input. -/
def primeUnaryProg : PolyTimeFun Unary Bool :=
  congr (ite (isEmptyProg.comp tail) (const false)
    (allTrialsProg.comp ((descendingUnaryProg.comp tail).pair (PolyTimeFun.id _))))
    (fun q => decide q.length.Prime) (by
      intro q
      change primeUnary q = _
      exact primeUnary_eq q)

@[simp] theorem primeUnaryProg_apply (q : Unary) : primeUnaryProg q = decide q.length.Prime := rfl

end MIPRE.LowDegree.DegreeArithmetic

end

end

/- MIPRE.Foundations.LowDegree.UnaryPrimePower -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A capped unary program for maximal prime-power divisors -/

noncomputable section

namespace MIPRE.LowDegree.DegreeArithmetic

open Cost Cost.PolyTimeFun Polynomial

/-- Target integer, candidate prime, and current prime power, all unary. -/
abbrev PrimePowerState := Unary × Unary × Unary

/-- Advance a dividing prime power, capping every replacement by the target input. -/
def primePowerStep (s : PrimePowerState) : PrimePowerState :=
  let candidate := unary (s.2.1.length * s.2.2.length)
  if candidate.length ∣ s.1.length then (s.1, s.2.1, candidate.take s.1.length) else s

def primePowerStepProg : PolyTimeFun (PrimePowerState × Unit) PrimePowerState :=
  let n := fst.comp fst
  let q := fst.comp (snd.comp fst)
  let r := snd.comp (snd.comp fst)
  let candidate := mulUnaryProg.comp (q.pair r)
  congr (ite (dvdUnaryProg.comp (candidate.pair n))
    (n.pair (q.pair (take.comp (candidate.pair n)))) fst)
    (fun s => primePowerStep s.1) (by
      rintro ⟨⟨n, q, r⟩, x⟩
      change (if decide ((unary (q.length * r.length)).length ∣ n.length)
        then (n, q, (unary (q.length * r.length)).take n.length) else (n, q, r)) = _
      simp only [decide_eq_true_eq, primePowerStep])

theorem primePowerStep_shape (s : PrimePowerState) :
    (primePowerStep s).1 = s.1 ∧ (primePowerStep s).2.1 = s.2.1 ∧
      (primePowerStep s).2.2.length ≤ max s.2.2.length s.1.length := by
  dsimp only [primePowerStep]
  split
  · exact ⟨rfl, rfl, (List.length_take_le _ _).trans (le_max_right _ _)⟩
  · exact ⟨rfl, rfl, le_max_left _ _⟩

theorem fold_primePowerStep_shape (u : Unary) (s : PrimePowerState) :
    (u.foldl (fun s _ => primePowerStep s) s).1 = s.1 ∧
      (u.foldl (fun s _ => primePowerStep s) s).2.1 = s.2.1 ∧
      (u.foldl (fun s _ => primePowerStep s) s).2.2.length ≤ max s.2.2.length s.1.length := by
  induction u generalizing s with
  | nil => exact ⟨rfl, rfl, le_max_left _ _⟩
  | cons x u ih =>
    obtain ⟨hn, hq, hr⟩ := primePowerStep_shape s
    obtain ⟨hn', hq', hr'⟩ := ih (primePowerStep s)
    refine ⟨hn'.trans hn, hq'.trans hq, ?_⟩
    rw [hn] at hr'
    exact hr'.trans (max_le hr (le_max_right _ _))

theorem primePowerStep_bounded : FoldBounded primePowerStepProg (6 * X + 6) := by
  intro u s pre post _
  change esize (pre.foldl (fun s _ => primePowerStep s) s) ≤ _
  obtain ⟨hn, hq, hr⟩ := fold_primePowerStep_shape pre s
  have he := esize_unary_list (pre.foldl (fun s _ => primePowerStep s) s).2.2
  have hs : esize s = esize s.1 + (esize s.2.1 + esize s.2.2 + 1) + 1 := rfl
  have hsn := length_le_esize_list s.1
  have hsr := length_le_esize_list s.2.2
  rw [esize_prod, esize_prod, hn, hq, he]
  simp only [esize_prod, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- The capped maximum-power search. -/
def rawPrimePower (n q : Unary) : Unary :=
  (n.foldl (fun s _ => primePowerStep s) (n, q, [()])).2.2

/-- Uniform polynomial-time implementation of the capped maximum-power search. -/
def rawPrimePowerProg : PolyTimeFun (Unary × Unary) Unary :=
  (snd.comp snd).comp ((foldl primePowerStepProg (6 * X + 6) primePowerStep_bounded).comp
    (fst.pair (fst.pair (snd.pair (const [()])))))

@[simp] theorem rawPrimePowerProg_apply (n q : Unary) : rawPrimePowerProg (n, q) = rawPrimePower n q := rfl

theorem primePowerStep_progress (n q j : ℕ) (hn : 0 < n) (hq : q.Prime)
    (hj : j < n.factorization q) :
    primePowerStep (unary n, unary q, unary (q ^ j)) =
      (unary n, unary q, unary (q ^ (j + 1))) := by
  have hd : q ^ (j + 1) ∣ n := (hq.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
  have hle : q ^ (j + 1) ≤ n := Nat.le_of_dvd hn hd
  simp only [primePowerStep, length_unary, ← pow_succ', hd, ↓reduceIte]
  rw [List.take_of_length_le (by simpa using hle)]

theorem primePowerStep_fixed (n q : ℕ) (hn : 0 < n) (hq : q.Prime) :
    primePowerStep (unary n, unary q, unary (q ^ n.factorization q)) =
      (unary n, unary q, unary (q ^ n.factorization q)) := by
  have hd := Nat.pow_succ_factorization_not_dvd hn.ne' hq
  simp only [primePowerStep, length_unary, ← pow_succ', hd, ↓reduceIte]

theorem iterate_primePowerStep (n q t : ℕ) (hn : 0 < n) (hq : q.Prime) :
    primePowerStep^[t] (unary n, unary q, [()]) =
      (unary n, unary q, unary (q ^ min t (n.factorization q))) := by
  induction t with
  | zero => simp [unary]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases ht : t < n.factorization q
    · rw [min_eq_left ht.le, primePowerStep_progress n q t hn hq ht,
        min_eq_left (by omega : t + 1 ≤ n.factorization q)]
    · rw [min_eq_right (by omega : n.factorization q ≤ t), primePowerStep_fixed n q hn hq,
        min_eq_right (by omega : n.factorization q ≤ t + 1)]

theorem fold_primePowerStep (u : Unary) (s : PrimePowerState) :
    u.foldl (fun s _ => primePowerStep s) s = primePowerStep^[u.length] s := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

/-- Unary input length supplies enough iterations to reach the maximal prime-power divisor. -/
theorem rawPrimePower_correct (n q : ℕ) (hq : q.Prime) :
    rawPrimePower (unary n) (unary q) = unary (q ^ n.factorization q) := by
  by_cases hn : n = 0
  · subst n
    simp [rawPrimePower, unary]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hd : q ^ n.factorization q ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr le_rfl
    have hpow := Nat.le_of_dvd hpos hd
    have htwo := Nat.pow_le_pow_left hq.two_le (n.factorization q)
    have hexp : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
    have hb : n.factorization q ≤ n := by omega
    rw [rawPrimePower, fold_primePowerStep, length_unary, iterate_primePowerStep n q n hpos hq,
      min_eq_right hb]

/-- Nonprime candidates contribute the neutral degree one. -/
def primePowerUnary (n q : Unary) : Unary :=
  if q.length.Prime then rawPrimePower n q else [()]

/-- One total polynomial-time program for each prime's contribution to a unary degree. -/
def primePowerUnaryProg : PolyTimeFun (Unary × Unary) Unary :=
  congr (ite (primeUnaryProg.comp snd) rawPrimePowerProg (const [()]))
    (fun s => primePowerUnary s.1 s.2) (by
      rintro ⟨n, q⟩
      change (if decide q.length.Prime then rawPrimePower n q else [()]) = _
      simp only [decide_eq_true_eq, primePowerUnary])

@[simp] theorem primePowerUnaryProg_apply (n q : Unary) :
    primePowerUnaryProg (n, q) = primePowerUnary n q := rfl

/-- The output is exactly the canonical prime-power component of the target degree. -/
theorem primePowerUnary_correct (n q : ℕ) :
    primePowerUnary (unary n) (unary q) = unary (q ^ n.factorization q) := by
  by_cases hq : q.Prime
  · simp only [primePowerUnary, length_unary, hq, ↓reduceIte]
    exact rawPrimePower_correct n q hq
  · simp [primePowerUnary, hq, Nat.factorization_eq_zero_of_not_prime n hq, unary]

end MIPRE.LowDegree.DegreeArithmetic

end

end

/- MIPRE.Foundations.LowDegree.BinaryDegreeDecomposition -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Executable prime-power decomposition of a unary requested degree -/

noncomputable section

namespace MIPRE.LowDegree.DegreeArithmetic

open Cost Cost.PolyTimeFun

/-- Enumerate all candidate prime indices in ascending order. -/
def ascendingUnary (u : Unary) : List Unary := (descendingUnary u).reverse

theorem descendingUnary_cons (u : Unary) :
    descendingUnary (() :: u) = (() :: u) :: descendingUnary u := by
  exact recordIterates_cons List.tail (() :: u) (() :: u)

/-- The enumeration is the bounded canonical unary list from zero to the input. -/
theorem ascendingUnary_eq (u : Unary) :
    ascendingUnary u = List.ofFn (fun i : Fin (u.length + 1) => unary (i : ℕ)) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases x
    rw [ascendingUnary, descendingUnary_cons, List.reverse_cons]
    change ascendingUnary u ++ [() :: u] = _
    rw [ih]
    conv_rhs => rw [List.ofFn_succ']
    simp only [Fin.val_castSucc, Fin.val_last, List.concat_eq_append]
    have hu : unary (u.length + 1) = () :: u := by
      change () :: unary u.length = () :: u
      rw [unary_length]
    simp only [List.length_cons]
    rw [hu]

/-- A polynomial-time ascending unary enumeration. -/
def ascendingUnaryProg : PolyTimeFun Unary (List Unary) := PolyTimeFun.reverse.comp descendingUnaryProg

@[simp] theorem ascendingUnaryProg_apply (u : Unary) : ascendingUnaryProg u = ascendingUnary u := rfl

/-- Prime indices paired with their maximal dividing prime power; neutral entries have power one. -/
def primePowerPairs (u : Unary) : List (Unary × Unary) :=
  (ascendingUnary u).map (fun q => (q, primePowerUnary u q))

/-- One globally polynomial-time prime-power decomposition program. -/
def primePowerPairsProg : PolyTimeFun Unary (List (Unary × Unary)) :=
  (mapWith (fst.pair (primePowerUnaryProg.comp (snd.pair fst)))).comp
    (ascendingUnaryProg.pair (PolyTimeFun.id _))

@[simp] theorem primePowerPairsProg_apply (u : Unary) : primePowerPairsProg u = primePowerPairs u := rfl

/-- The executing decomposition agrees exactly with the mathematical prime-power factors. -/
theorem primePowerPairs_eq (n : ℕ) :
    primePowerPairs (unary n) = List.ofFn (fun i : Fin (n + 1) =>
      (unary (i : ℕ), unary ((i : ℕ) ^ n.factorization (i : ℕ)))) := by
  rw [primePowerPairs, ascendingUnary_eq, length_unary, List.map_ofFn]
  congr 1
  funext i
  dsimp only [Function.comp_def]
  rw [primePowerUnary_correct]

/-- Decoding the listed powers gives the factor list whose product is the requested degree. -/
theorem primePowerPairs_degrees (n : ℕ) :
    (primePowerPairs (unary n)).map (fun s => s.2.length) = BinaryDegreeFactors.degreeFactors n := by
  rw [primePowerPairs_eq, List.map_ofFn, BinaryDegreeFactors.degreeFactors]
  congr 1
  funext i
  exact length_unary _

/-- Every positive degree is the product of the computed prime-power contributions. -/
theorem primePowerPairs_prod (n : ℕ) (hn : 0 < n) :
    ((primePowerPairs (unary n)).map (fun s => s.2.length)).prod = n := by
  rw [primePowerPairs_degrees]
  exact BinaryDegreeFactors.degreeFactors_prod n hn

/-- Computed prime-power contributions are pairwise coprime. -/
theorem primePowerPairs_pairwise (n : ℕ) :
    ((primePowerPairs (unary n)).map (fun s => s.2.length)).Pairwise Nat.Coprime := by
  rw [primePowerPairs_degrees]
  exact BinaryDegreeFactors.degreeFactors_pairwise n

end MIPRE.LowDegree.DegreeArithmetic

end

end


