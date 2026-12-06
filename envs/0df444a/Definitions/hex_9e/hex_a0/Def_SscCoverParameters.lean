-- Prove2me | Definitions.hex_9e.hex_a0.Def_SscCoverParameters
-- name    : SscCoverParameters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:04.180313+00:00
-- url     : https://prove2.me/theorems/9ea082b1-b81d-548b-ac92-ed2b8819e763
-- title:
--   Computable sparsification and grouping parameters
-- statement:
--   Polynomial word routines compute the cutoff, clipped stopping threshold, and number of groups for every input size.

import Definitions.hex_ec.hex_cc.Def_SscCoverGuess
import Mathlib.Data.Nat.Sqrt

namespace Ssc.CoverParameters

open D1 WordCode WordFunction SetMask CoverTests

def splitter (n : ℕ) := (CoverGuess.precision n).sqrt+1
def ell (n : ℕ) := max 1 (n/splitter n)
def radix (n k : ℕ) := (6*n)/(k*ell n)+1
def feasible (n k : ℕ) := decide (0<k*ell n) && decide (k*ell n≤n)
def d (n m k : ℕ) := if feasible n k then (radix n k)^k else (k*ell n+1)*2^n+m+2
def limit (n m k : ℕ) := if feasible n k then min m (ell n*min m ((radix n k)^k)) else m
def groups (n : ℕ) := 2^(CoverGuess.precision n/4)

theorem ellPos (n : ℕ) : 0<ell n := (by decide : 0<1).trans_le (le_max_left ..)
theorem groupsPos (n : ℕ) : 0<groups n := Nat.two_pow_pos _
theorem groupsBound (n : ℕ) : groups n≤2*(n+1) :=
  (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.div_le_self _ 4)).trans
    (by simpa [CoverGuess.precision,two_mul] using ModulusParameters.population n)
theorem dPos (n m k : ℕ) : 0<d n m k := by unfold d;split <;> first | apply Nat.pow_pos (Nat.succ_pos _) | omega

theorem clipped (m ell a : ℕ) (pos : 0<ell) : min m (ell*min m a)=min m (ell*a) := by
  by_cases h : a≤m
  · rw [Nat.min_eq_right h]
  · have big : m≤a := by omega
    rw [Nat.min_eq_left big,Nat.min_eq_left (Nat.le_mul_of_pos_left _ pos),Nat.min_eq_left (big.trans (Nat.le_mul_of_pos_left _ pos))]

theorem limitEq (n m k : ℕ) : limit n m k=min m (ell n*d n m k) := by
  unfold limit d
  split
  · exact clipped _ _ _ (ellPos _)
  · exact (Nat.min_eq_left ((by omega : m≤(k*ell n+1)*2^n+m+2).trans (Nat.le_mul_of_pos_left _ (ellPos _)))).symm

variable {b : ℕ} {n m k : Store b→ℕ}

noncomputable def sqrtCode (N : Number n) : Number (fun s=>(n s).sqrt) := by
  let i := plus (headIndex b) (constant 1)
  apply (number (leTest (times i i) (lift N)) N).convert
  intro s; apply congrArg natWord
  simp only [Fin.cons_zero,Fin.tail_cons,lengthNat,←Nat.le_sqrt]
  exact (BlockDigits.below (n s) (n s).sqrt).trans (Nat.min_eq_right (Nat.sqrt_le_self _))

noncomputable def ellCode (N : Number n) : Number (fun s=>ell (n s)) :=
  larger (constant 1) (quotient N (plus (sqrtCode (CoverGuess.precisionCode N)) (constant 1)))

noncomputable def limitCode (N : Number n) (M : Number m) (K : Number k) : Number (fun s=>limit (n s) (m s) (k s)) := by
  let e := ellCode N
  let den := times K e
  let ok := conj (strict (constant 0) den) (leTest den N)
  let rad := plus (quotient (times (constant 6) N) den) (constant 1)
  let small := smaller M (times e (cappedPower rad K M))
  apply (whenTrue ok small M).convert
  intro s
  change (if feasible (n s) (k s) then natWord (min (m s) (ell (n s)*min (m s) ((radix (n s) (k s))^(k s)))) else natWord (m s))=natWord (limit (n s) (m s) (k s))
  cases h : feasible (n s) (k s) <;> simp [limit,h]

def groupsCode (N : Number n) : Number (fun s=>groups (n s)) := by
  let p := quotient (CoverGuess.precisionCode N) (constant 4)
  apply (cappedPower (constant 2) p (times (constant 2) (plus N (constant 1)))).convert
  intro s; exact congrArg natWord (Nat.min_eq_right (groupsBound _))

end Ssc.CoverParameters


