-- Prove2me | Definitions.hex_10.hex_97.Def_SscHamStream
-- name    : SscHamStream
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:38:31.528686+00:00
-- url     : https://prove2.me/theorems/10979486-93fe-5fe3-9b0a-2599e954df82
-- title:
--   Stream of sparse directed graphs
-- statement:
--   Set the sparsification parameters, bound the length of the queried words and configure the physical stream.

import Definitions.hex_77.hex_d7.Def_SscHamCheck
import Definitions.hex_9e.hex_a0.Def_SscCoverParameters
import Definitions.hex_ae.hex_4e.Def_SscSparseRun

namespace Ssc.HamStream

open D1 WordCode WordFunction TapeTask HamMasks HamCuts

def ell (n : ℕ) := max 1 (n/max 2 ((CoverGuess.precision n)^2))
def radix (n : ℕ) := 6*n/ell n+1
def d (n m : ℕ) := if 2≤n then (radix n)^2 else 2^m+1
def limit (n m : ℕ) := if 2≤n then min m (ell n*(radix n)^2) else m
def costBits (n m l : ℕ) := 2*l*CoverGuess.precision n+l*Nat.clog 2 m

theorem ellPos (n : ℕ) : 0<ell n := Nat.zero_lt_one.trans_le (le_max_left ..)
theorem ellSmall {n : ℕ} (h : 2≤n) : ell n≤n/2 :=
  max_le (by omega) (Nat.div_le_div_left (le_max_left ..) (by decide))
theorem dPos (n m : ℕ) : 0<d n m := by
  unfold d
  split
  · exact Nat.pow_pos (Nat.succ_pos _)
  · exact Nat.succ_pos _
theorem clipped (n m : ℕ) : limit n m=min m (ell n*d n m) := by
  unfold limit d
  split
  · rfl
  · have msmall : m≤2^m+1 := (Nat.lt_two_pow_self.le).trans (Nat.le_succ _)
    exact (Nat.min_eq_left (msmall.trans (Nat.le_mul_of_pos_left _ (ellPos n)))).symm

variable {b : ℕ} {n m : Store b→ℕ}
def ellCode (N : Number n) : Number (fun s=>ell (n s)) :=
  larger (constant 1) (quotient N (larger (constant 2) (fixedPower (CoverGuess.precisionCode N) 2)))
noncomputable def limitCode (N : Number n) (M : Number m) : Number (fun s=>limit (n s) (m s)) := by
  let e := ellCode N
  let r := plus (quotient (times (constant 6) N) e) (constant 1)
  apply (whenTrue (leTest (constant 2) N) (smaller M (times e (fixedPower r 2))) M).convert
  intro s
  change (if decide (2≤n s) then natWord (min (m s) (ell (n s)*(radix (n s))^2)) else natWord (m s))=natWord (limit (n s) (m s))
  by_cases h : 2≤n s <;> simp [limit,h]

variable {m n : ℕ} (src dst : Fin m→Fin n) (G : Finset (Fin m))
def family : Family m := Finset.univ.filter (fun S=>HamCheck.member (context src dst G) (SetMask.write S))
def parts (l q : ℕ) := (FamilyCursor.stream (small (family src dst G) l)).map (Shrink.output (small (family src dst G) l) q)
def config (l q : ℕ) (env : List Bool) :=
  let ctx := context src dst G
  FamilyFold.layout (CursorTask.config ctx l) (SparseFold.shared (ShrinkTask.cfg ctx l q) env)

theorem oracleWidth (S : Finset (Fin m)) (l : ℕ) (within : S.card≤l) :
    let ctx := context src dst G
    HamCheck.colorWidth ctx (SetMask.write S)+HamCheck.competitorWidth ctx (SetMask.write S)≤costBits n m l := by
  intro ctx
  let U := HamCuts.terminals src dst S
  have uc : U.card≤2*S.card := by
    have h := Finset.card_union_le (S.image src) (S.image dst)
    have a := Finset.card_image_le (f:=src) (s:=S)
    have b := Finset.card_image_le (f:=dst) (s:=S)
    change (S.image src ∪ S.image dst).card≤2*S.card;omega
  have un : U.card≤n := by simpa using Finset.card_le_univ U
  have cols : HamColorWords.width U.card≤2*l*CoverGuess.precision n :=
    Nat.mul_le_mul (uc.trans (Nat.mul_le_mul_left _ within)) (Nat.clog_monotone 2 (by omega : U.card-1+1≤n+1))
  have subsets : BlockDigits.width m S.card≤l*Nat.clog 2 m := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
    rw [Nat.mul_comm l,pow_mul]
    exact (Nat.choose_le_pow m S.card).trans ((Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) within))
  have m_ : mSize ctx=m := by simp [ctx,mSize,context]
  rw [HamCheck.colorWidth,HamCheck.termCount,HamCheck.competitorWidth,HamCheck.count,m_]
  exact Nat.add_le_add cols subsets

end Ssc.HamStream


