-- Prove2me | Definitions.hex_10.hex_52.Def_Prove2MeOravcovaSotakConditional
-- name    : Prove2MeOravcovaSotakConditional
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:19.019783+00:00
-- url     : https://prove2.me/theorems/1052b635-bd63-549d-aa13-131b826af40b
-- title:
--   Maximum chromatic numbers for five to eight integer distances, conditional on runner classifications — definitions
-- statement:
--   The list represents a finite set of distinct positive speeds with gcd one. Loneliness is the maximum over one period of the least distance to an integer. The four structural hypotheses give the explicit permitted families and complete sporadic tables in each size. The actual distance graph joins integers whose positive absolute difference is in the list.
-- source:
--   Oravcová and Soták, On a problem concerning integer distance graphs, Conjecture 2.7, https://arxiv.org/abs/2401.12347

import Mathlib

namespace Prove2MeOravcovaSotakConditional

open scoped BigOperators

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1-Int.fract x)

noncomputable def loneliness (D : List ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf {y : ℝ | ∃ d ∈ D, y=phaseDistance ((d : ℝ)*t)}) ''
    Set.Icc (0 : ℝ) 1)

def Primitive (k : ℕ) (D : List ℕ) : Prop :=
  D.length=k ∧ D.Nodup ∧ (∀ d ∈ D, 0 < d) ∧ D.foldr Nat.gcd 0=1

def NearTight (k : ℕ) (D : List ℕ) : Prop :=
  loneliness D < 1/(k : ℝ)

def ContainsDilation (W D : List ℕ) : Prop :=
  ∃ r : ℝ, 0<r ∧ ∀ w ∈ W, ∃ d ∈ D, (d : ℝ)=r*(w : ℝ)

def TwoParameterForm (D : List ℕ) : Prop :=
  ∃ s t : ℤ,
    D.Perm ([s,t,s+t,2*s+t,3*s+t,3*s+2*t].map Int.natAbs)

def cliqueFamily (k s : ℕ) : List ℕ :=
  (k*s) :: List.range' 1 (k-1)
def sporadic (k : ℕ) : List (List ℕ) :=
  match k with
  | 5 => [
    [1, 3, 4, 5, 9],
    [1, 2, 3, 5, 8],
    [1, 3, 4, 5, 18],
    [1, 4, 5, 6, 7],
    [1, 3, 4, 5, 11],
    [1, 7, 8, 9, 15],
    [2, 5, 7, 8, 9],
    [2, 3, 5, 8, 19],
    [3, 5, 8, 9, 13],
    [3, 5, 8, 11, 13],
    [1, 3, 4, 5, 27],
    [1, 4, 5, 6, 27]]
  | 6 => [
    [1, 2, 5, 6, 7, 8],
    [2, 5, 6, 8, 10, 11],
    [1, 4, 5, 6, 7, 22],
    [1, 2, 3, 5, 8, 18],
    [2, 3, 5, 6, 8, 11],
    [2, 5, 6, 7, 8, 11],
    [1, 3, 4, 5, 18, 46],
    [1, 3, 4, 5, 7, 24],
    [1, 4, 5, 6, 7, 33]]
  | 7 => [
    [1, 2, 3, 4, 5, 7, 12],
    [1, 2, 3, 4, 5, 7, 18],
    [1, 2, 3, 4, 5, 7, 24],
    [1, 2, 5, 6, 7, 8, 39],
    [1, 3, 4, 5, 6, 7, 11],
    [1, 3, 4, 5, 6, 9, 28],
    [1, 3, 4, 5, 7, 11, 12],
    [1, 3, 4, 5, 7, 11, 18],
    [1, 3, 4, 5, 7, 11, 24],
    [1, 3, 4, 5, 7, 11, 30],
    [1, 3, 4, 5, 7, 11, 36],
    [1, 3, 4, 5, 7, 13, 18],
    [1, 3, 4, 5, 7, 24, 71],
    [1, 3, 4, 5, 13, 14, 18],
    [1, 4, 5, 6, 7, 10, 11],
    [1, 4, 5, 6, 7, 11, 13],
    [1, 4, 5, 6, 7, 11, 16],
    [1, 4, 5, 6, 7, 11, 23],
    [1, 4, 5, 6, 7, 11, 26],
    [1, 4, 5, 6, 7, 11, 29],
    [1, 4, 5, 6, 7, 11, 39],
    [1, 4, 5, 6, 7, 11, 52],
    [1, 4, 5, 6, 7, 11, 65],
    [1, 5, 6, 11, 16, 17, 112],
    [2, 6, 7, 8, 10, 13, 14],
    [2, 7, 9, 11, 12, 13, 20],
    [2, 7, 9, 11, 13, 20, 54]]
  | 8 => [
    [1, 2, 3, 4, 5, 7, 18, 40],
    [1, 2, 3, 4, 5, 7, 18, 80],
    [1, 2, 5, 6, 7, 8, 11, 13],
    [1, 3, 4, 5, 6, 7, 11, 32],
    [1, 3, 4, 5, 7, 11, 12, 32],
    [1, 3, 4, 5, 7, 11, 13, 24],
    [1, 3, 4, 5, 7, 11, 18, 32],
    [1, 3, 4, 5, 7, 11, 24, 62],
    [1, 3, 4, 5, 7, 11, 30, 56],
    [1, 3, 4, 5, 7, 13, 18, 40],
    [1, 3, 4, 5, 7, 13, 24, 29],
    [1, 4, 5, 6, 7, 10, 11, 32],
    [1, 4, 5, 6, 7, 11, 23, 32],
    [1, 4, 5, 6, 7, 11, 26, 32],
    [1, 4, 5, 6, 7, 11, 32, 36],
    [1, 5, 6, 7, 8, 11, 13, 19],
    [1, 5, 6, 7, 8, 11, 13, 21]]
  | _ => []

def Listed (k : ℕ) (D : List ℕ) : Prop :=
  ∃ E ∈ sporadic k, D.Perm E

def R5 : Prop :=
  ∀ D, Primitive 5 D → NearTight 5 D →
    ContainsDilation [1,2,3,4] D ∨ ContainsDilation [1,3,4,7] D ∨ Listed 5 D

def R6 : Prop :=
  ∀ D, Primitive 6 D → NearTight 6 D →
    ContainsDilation [1,2,3,4,5] D ∨ ContainsDilation [1,3,4,5,9] D ∨
      TwoParameterForm D ∨ Listed 6 D

def R7 : Prop :=
  ∀ D, Primitive 7 D → NearTight 7 D →
    (∃ s : ℕ, 0<s ∧ D.Perm (cliqueFamily 7 s)) ∨ Listed 7 D

def R8 : Prop :=
  ∀ D, Primitive 8 D → NearTight 8 D →
    (∃ s : ℕ, 0<s ∧ D.Perm (cliqueFamily 8 s)) ∨
    (∃ s : ℕ, 0<s ∧ D.Perm (8*s :: [1,2,3,4,5,7,12])) ∨
    (∃ s : ℕ, 0<s ∧ D.Perm (8*s :: [1,4,5,6,7,11,13])) ∨ Listed 8 D

def graph (D : List ℕ) : SimpleGraph ℤ where
  Adj i j := i≠j ∧ (i-j).natAbs ∈ D
  symm.symm := by
    intro i j h
    exact ⟨h.1.symm, by rw [← Int.natAbs_neg (j-i), neg_sub]; exact h.2⟩
  loopless.irrefl := by simp

def Classified (k : ℕ) (D : List ℕ) : Prop :=
  (∃ s : ℕ, 0<s ∧ D.Perm (cliqueFamily k s)) ∨
    (k=5 ∧ (D.Perm [1,2,3,5,8] ∨ D.Perm [1,4,5,6,7])) ∨
    (k=7 ∧ D.Perm [1,2,3,4,5,7,12])

end Prove2MeOravcovaSotakConditional


