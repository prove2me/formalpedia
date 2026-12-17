-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a265284
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:14.052217+00:00
-- url     : https://prove2.me/submissions/ee8e2758-3d9c-4eb8-b44a-ccd6a6be8dca

import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_2e.hex_87.Def_Sublemma_Rem_oeis_a265284

set_option autoImplicit false

open Problem

namespace A265284
open Problem

def P (b : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => b :: (!b) :: P b n

lemma sP (n) (t : List Bool) : scan true false (P true n ++ t) = P false n ++ scan true false t := by
  induction n <;> simp_all [P, scan, rule94]

lemma hP (b n) : b :: P (!b) n = P b n ++ [b] := by
  induction n <;> simp_all [P]

lemma sn (b n) : P b n ++ [b, !b] = b :: (!b) :: P b n := by
  induction n <;> simp_all [P]

def E (k : Nat) := [true,true,false] ++ P true (2*k) ++ [true,true]
def O (k : Nat) := [true,true,true,false] ++ P true (2*k) ++ [true,true,true]

lemma nE (k) : next (E k) = O k := by
  simp only [next, E, List.append_assoc, List.cons_append, List.nil_append, scan]
  rw [sP]
  simpa [scan, rule94, O] using congrArg (fun l => [true,true,true] ++ l ++ [true,true,true]) (hP false (2*k)).symm

lemma nO (k) : next (O k) = E (k+1) := by
  simp only [next, O, List.append_assoc, List.cons_append, List.nil_append, scan]
  rw [sP]
  suffices h : P false (2*k) ++ [false,true,false,true,true] = false :: true :: false :: (P true (2*k) ++ [true,true]) by
    simpa [scan, rule94, E, Nat.mul_add, P] using h
  have h := congrArg (· ++ [true,true]) (hP false (2*k))
  have j := congrArg (· ++ [false,true,true]) (sn false (2*k))
  simp only [Bool.not_false, List.append_assoc, List.cons_append, List.nil_append] at h j
  rw [j, ← h]

lemma rows (k : Nat) : row (2*k+2) = E k ∧ row (2*k+3) = O k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have he : row (2*k+4) = E (k+1) := by rw [row, ih.2, nO]
    exact ⟨he, by rw [show 2*(k+1)+3 = 2*k+4+1 by ring, row, he, nE]⟩

lemma oA (x y : List Bool) : ones (x ++ y) = ones x + ones y := by
  induction x <;> simp_all [ones, add_assoc]

lemma oP (b n) : ones (P b n) = (n : Int) := by
  induction n <;> cases b <;> simp_all [P, ones] <;> omega

lemma C (k : Nat) : ones (row (2*k+2)) = 2*k+4 ∧ ones (row (2*k+3)) = 2*k+6 := by
  refine ⟨?_, ?_⟩ <;> simp [(rows k).1, (rows k).2, E, O, oA, oP, ones] <;> omega

lemma T (k : Nat) : a (2*k+1) = 2*(k:Int)^2+8*k+4 ∧ a (2*k+2) = 2*(k:Int)^2+10*k+8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : a (2*k+3) = a (2*k+2) + ones (row (2*k+3)) := rfl
    have h2 : a (2*k+4) = a (2*k+3) + ones (row (2*k+4)) := rfl
    have := C k
    have := C (k+1)
    simp only [show 2*(k+1)+1 = 2*k+3 by ring, show 2*(k+1)+2 = 2*k+4 by ring] at *
    push_cast at *
    constructor <;> linarith

lemma F (n : Nat) (hn : 0 < n) : 4*a n = 2*(n:Int)^2 + 12*n - (-1)^n + 1 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+1 ∨ n = 2*k+2 := ⟨(n-1)/2, by omega⟩
  all_goals simp [(T k).1, (T k).2, pow_succ, pow_mul]; ring

lemma R (k : Nat) : a (k+5) = 2*a (k+4) - 2*a (k+2) + a (k+1) := by
  have h5 := F (k+5) (by omega)
  have h4 := F (k+4) (by omega)
  have h2 := F (k+2) (by omega)
  have h1 := F (k+1) (by omega)
  norm_num [pow_add] at *
  nlinarith

end A265284
open A265284 Problem in
theorem solution :
    (∀ n : Nat, 0 < n → 4*a n = 2*(n:Int)^2 + 12*n - (-1)^n + 1) ∧
    (∀ n : Nat, 1 < n → Even n → 2*a n = (n:Int)^2 + 6*n) ∧
    (∀ n : Nat, Odd n → 2*a n = (n:Int)^2 + 6*n + 1) ∧
    (∀ n : Nat, 4 < n → a n = 2*a (n-1) - 2*a (n-3) + a (n-4)) ∧
    (∀ n : Nat, productCoeff n = numeratorCoeff n) :=
  ⟨F, fun n _ e => by have := F n (by omega); rw [e.neg_one_pow] at this; linarith,
    fun n o => by have := F n o.pos; rw [o.neg_one_pow] at this; linarith,
    fun n h => by obtain ⟨k, rfl⟩ : ∃ k, n = k+5 := ⟨n-5, by omega⟩; exact R k,
    fun n => by rcases n with _|_|_|_|_|k <;> try decide
                simp [productCoeff, numeratorCoeff]; linarith [R k]⟩
