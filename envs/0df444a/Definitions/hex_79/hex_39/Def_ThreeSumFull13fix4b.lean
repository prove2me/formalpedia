-- Prove2me | Definitions.hex_79.hex_39.Def_ThreeSumFull13fix4b
-- name    : ThreeSumFull13fix4b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:56:43.400322+00:00
-- url     : https://prove2.me/theorems/7939bf5b-49e5-5d5f-bf2b-7c8ea75ae697
-- title:
--   ThreeSumFull13fix4b
-- statement:
--   ThreeSumFull13fix4b is the second split part of the former chunk 13fix3 in the ThreeSum development, following the published chunk 13fix4a. It contains the remaining units with the same statements and proofs as the staged 13fix4b development importing only the published 13fix4a predecessor.

import Definitions.hex_6d.hex_de.Def_ThreeSumFull13fix4a
import Mathlib
import Mathlib.Tactic.Positivity

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightSelectedPrime (from Submission/Submission/ThreeSum/LightSelectedPrime.lean) -/

/-!
# Executing the deterministic square-root prime selection

The candidate pool is scanned by the verified primality program. Its first
entry is exactly the minimum used by `LocalCoverBounds.selectedPrime`.
The input threshold is positive; the routine has no primality oracle or
externally supplied list of candidates.
-/

namespace ThreeSum.LightSelectedPrime

open Light LocalCoverBounds LightResidues

set_option maxHeartbeats 1000000

theorem prime_zero_eq_selectedPrime (N : ℕ) :
    LightPrimePool.prime (rootCeiling N) 0 = selectedPrime N := by
  apply Nat.le_antisymm
  · have hs := selectedPrime_spec N
    apply LightPrimePool.prime_zero_le_mem
    exact LightPrimePool.mem_values.mpr ⟨hs.1,hs.2.1,by omega⟩
  · unfold selectedPrime
    apply Finset.min'_le
    exact mem_primeCandidates.mpr
      (LightPrimePool.prime_zero_spec (rootCeiling_pos N))

def body (pSqrt pPool : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSqrt [(Expr.op Op.sub (v 0 ) ( k 1))] 2 ) (Stmt.seq (
  .set 3 ((Expr.op Op.add (v 2 ) ( k 1))) ) (Stmt.seq (
  .call pPool [v 3,v 1] 4 ) (
  .set 0 (M (v 1))
))))

def time (N : ℕ) : ℕ := sqrtTime (N-1)+LightPrimePool.time (rootCeiling N)+100
def space (free N : ℕ) : ℕ := LightPrimePool.space free (rootCeiling N)
def word (N : ℕ) : ℕ := 100*(N+1)

structure Procs (P : Program) (pMain : ℕ) where
  pSqrt : ℕ
  pPool : ℕ
  sqrt : P[pSqrt]? = some sqrtBody
  pool : LightPrimePool.Procs P pPool
  main : P[pMain]? = some (body pSqrt pPool)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {N free : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hN : 0 < N) (hspace : space free N ≤ lim.space)
    (hword : (word N : ℤ) ≤ lim.word) :
    Meets lim P pMain d [N,free] μ (time N)
      (fun r μ' => r = (selectedPrime N : ℤ) ∧
        SegN μ' free (LightPrimePool.values (rootCeiling N)) ∧ Kept μ μ' free) := by
  have hypos := rootCeiling_pos N
  have hy : rootCeiling N ≤ N+1 := by
    unfold rootCeiling
    have hh := Nat.sqrt_le_self (N-1)
    omega
  have hwordZ : 100*((N : ℤ)+1) ≤ lim.word := by exact_mod_cast hword
  have hsub : (N : ℤ)-1 = ((N-1 : ℕ) : ℤ) := by omega
  have hrootWord : (rootCeiling N : ℤ) ≤ lim.word := by omega
  have hpoolWord : (LightPrimePool.word (rootCeiling N) : ℤ) ≤ lim.word := by
    unfold LightPrimePool.word
    push_cast
    omega
  have hfree : free < lim.space := by
    unfold space LightPrimePool.space at hspace
    omega
  have hselectedWord : (selectedPrime N : ℤ) ≤ lim.word := by
    have hp := (selectedPrime_spec N).2.2
    omega
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((sqrt_meets (d := d+1) (K := N-1) S.sqrt μ (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (sqrt_meets (d := d+1) (K := N-1) S.sqrt μ (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsub, LightPrimePool.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsub, LightPrimePool.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsub, LightPrimePool.time] <;> omega)
      on_goal -1 => (rintro root μ₁ ⟨hr,hmem₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  have hr' : root+1 = (rootCeiling N : ℤ) := by
    simpa [rootCeiling] using congrArg (fun z : ℤ => z+1) hr
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rootCeiling N : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr', LightPrimePool.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr', LightPrimePool.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr', LightPrimePool.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.pool.meets (d := d+1) hw hd hypos hspace hpoolWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.pool.meets (d := d+1) hw hd hypos hspace hpoolWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPrimePool.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightPrimePool.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightPrimePool.time] <;> omega)
      on_goal -1 => (rintro count μ₂ ⟨hc,hseg,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hlen : 0 < (LightPrimePool.values (rootCeiling N)).length :=
    LightPrimePool.size_pos hypos
  have hfirst : μ₂ free = (selectedPrime N : ℤ) := by
    have hh := hseg 0 (by simp; exact hlen)
    rw [← prime_zero_eq_selectedPrime]
    change μ₂ free = ((LightPrimePool.values (rootCeiling N)).getD 0 0 : ℤ)
    rw [List.getD_eq_getElem _ _ hlen]
    simpa using hh
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (selectedPrime N : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfirst, LightPrimePool.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfirst, LightPrimePool.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfirst, LightPrimePool.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,hseg,hkept⟩

def program : Program :=
  [body 1 2,sqrtBody,LightPrimePool.body 3,
    LightPrimality.body 4,emodBody]

def procs : Procs program 0 :=
  ⟨1,2,rfl,⟨3,⟨4,rfl,rfl⟩,rfl⟩,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {N free : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hN : 0 < N) (hspace : space free N ≤ lim.space)
    (hword : (word N : ℤ) ≤ lim.word) :
    Meets lim program 0 d [N,free] μ (time N)
      (fun r μ' => r = (selectedPrime N : ℤ) ∧
        SegN μ' free (LightPrimePool.values (rootCeiling N)) ∧ Kept μ μ' free) :=
  procs.meets hw hd hN hspace hword

theorem pool_time_bound (y : ℕ) : LightPrimePool.time y ≤ 5000*(y+1)^3 := by
  have hlog := Nat.log_le_self 2 (4*y+1)
  have hres : residueBudget (4*y)+70 ≤ 172*y+190 := by
    unfold residueBudget
    omega
  have hprim : LightPrimality.time (4*y) (4*y) ≤ 4*y*(172*y+190)+70 := by
    unfold LightPrimality.time
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.sub_le _ _) hres) _
  have hpool : LightPrimePool.time y ≤ 3*y*(4*y*(172*y+190)+170)+100 := by
    unfold LightPrimePool.time
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    omega
  exact hpool.trans (by nlinarith [Nat.zero_le (y^3),Nat.zero_le (y^2)])

theorem time_bound (N : ℕ) : time N ≤ 6000*(N+2)^3 := by
  have hy : rootCeiling N ≤ N+1 := by
    unfold rootCeiling
    have hh := Nat.sqrt_le_self (N-1)
    omega
  have hp := pool_time_bound (rootCeiling N)
  have hs := Nat.sqrt_le_self (N-1)
  have hpow := Nat.pow_le_pow_left (show rootCeiling N+1 ≤ N+2 by omega) 3
  have hp' : LightPrimePool.time (rootCeiling N) ≤ 5000*(N+2)^3 :=
    hp.trans (Nat.mul_le_mul_left _ hpow)
  have hlinear : 18*Nat.sqrt (N-1)+112 ≤ 1000*(N+2)^3 := by
    have hl : 18*Nat.sqrt (N-1)+112 ≤ 1000*(N+2) := by omega
    exact hl.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) (N+2)))
  unfold time sqrtTime
  omega

end ThreeSum.LightSelectedPrime
end

section
/-! unit: Submission.ThreeSum.LightLocalParameters (from Submission/Submission/ThreeSum/LightLocalParameters.lean) -/

/-!
# Complete local integer parameter initialization

From the microblock half-size this program constructs the graph counts,
selects the deterministic prime, and computes the exact separable bucket
cap. The first six output cells are the graph counts; the next two contain
the prime and cap. Scratch may be reused by every stage.
-/

namespace ThreeSum.LightLocalParameters

open Light LocalCoverBounds

def numerator (h : ℕ) : ℕ :=
  4*(localPrime h+vertexCount (512*h) h)+localPrime h-1

def values (h : ℕ) : List ℤ :=
  LightLocalCounts.values h ++ [(localPrime h : ℤ),localBucketCap h]

def body (pCounts pPrime pDiv : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCounts [v 0,v 1,v 2] 3 ) (Stmt.seq (
  .call pPrime [v 3,v 2] 4 ) (Stmt.seq (
  .set 5 (M ((Expr.op Op.add (v 1 ) ( k 1)))) ) (Stmt.seq (
  .set 6 ((Expr.op Op.add ((Expr.op Op.mul (k 4 ) ( ((Expr.op Op.add (v 4 ) ( v 5))))) ) ( (Expr.op Op.sub (v 4 ) ( k 1))))) ) (Stmt.seq (
  .call pDiv [v 6,v 4] 7 ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 6))) (v 4) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 7))) (v 7) ) (
  .set 0 (v 4)
))))))))

def time (h : ℕ) : ℕ := LightLocalCounts.time h+
  LightSelectedPrime.time (localThreshold h)+
  LightSmallDivide.time (numerator h) (localPrime h)+200

def space (work h : ℕ) : ℕ :=
  max (LightLocalCounts.space work h) (LightSelectedPrime.space work (localThreshold h))

def word (h : ℕ) : ℕ := LightLocalCounts.word h+
  LightSelectedPrime.word (localThreshold h)+20*(localPrime h+vertexCount (512*h) h+1)

structure Procs (P : Program) (pMain : ℕ) where
  pCounts : ℕ
  pPrime : ℕ
  pDiv : ℕ
  counts : LightLocalCounts.Procs P pCounts
  prime : LightSelectedPrime.Procs P pPrime
  divide : P[pDiv]? = some LightSmallDivide.body
  main : P[pMain]? = some (body pCounts pPrime pDiv)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {h dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+5 ≤ lim.depth)
    (hout : dst+8 ≤ work) (hspace : space work h ≤ lim.space)
    (hword : (word h : ℤ) ≤ lim.word) :
    Meets lim P pMain d [h,dst,work] μ (time h)
      (fun r μ' => r = (localPrime h : ℤ) ∧ Seg μ' dst (values h) ∧
        KeptBut μ μ' work dst 8) := by
  have hcs : LightLocalCounts.space work h ≤ lim.space := (le_max_left _ _).trans hspace
  have hps : LightSelectedPrime.space work (localThreshold h) ≤ lim.space := (le_max_right _ _).trans hspace
  have hcw : (LightLocalCounts.word h : ℤ) ≤ lim.word := by
    have hn : LightLocalCounts.word h ≤ word h := by unfold word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hpw : (LightSelectedPrime.word (localThreshold h) : ℤ) ≤ lim.word := by
    have hn : LightSelectedPrime.word (localThreshold h) ≤ word h := by unfold word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hnumw : ((numerator h+localPrime h+2 : ℕ) : ℤ) ≤ lim.word := by
    have hn : numerator h+localPrime h+2 ≤ word h := by unfold numerator word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hsmall : ((20*(localPrime h+vertexCount (512*h) h+1) : ℕ) : ℤ) ≤ lim.word := by
    have hn : 20*(localPrime h+vertexCount (512*h) h+1) ≤ word h := by unfold word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hp := localPrime_pos h
  have hN := localThreshold_pos h
  have hwork : work ≤ lim.space := by unfold LightLocalCounts.space at hcs; omega
  have hhsize : 512*h+1 ≤ LightPascal.tableSize (512*h) := by
    unfold LightPascal.tableSize
    nlinarith
  have hh : h < lim.space := by unfold LightLocalCounts.space at hcs; omega
  have hNWord : (localThreshold h : ℤ) ≤ lim.word := by
    have hh : 100*((localThreshold h : ℤ)+1) ≤ lim.word := by
      simpa [LightSelectedPrime.word] using hpw
    omega
  have hnumEq : (4 : ℤ)*((localPrime h : ℤ)+(vertexCount (512*h) h : ℤ))+
      (localPrime h : ℤ)-1 = (numerator h : ℤ) := by unfold numerator; omega
  have hcapEq : numerator h/localPrime h = localBucketCap h := by
    rfl
  have hcapLe : localBucketCap h ≤ numerator h := by
    rw [← hcapEq]
    exact Nat.div_le_self _ _
  have hcapWord : (localBucketCap h : ℤ) ≤ lim.word := by omega
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.counts.meets (d := d+1) (μ := μ) (h := h) (dst := dst) (work := work) hw (by omega) (by omega) hcs hcw) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.counts.meets (d := d+1) (μ := μ) (h := h) (dst := dst) (work := work) hw (by omega) (by omega) hcs hcw) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro threshold μ₁ ⟨ht,hseg,hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.prime.meets (d := d+1) (μ := μ₁) (N := localThreshold h) (free := work) hw (by omega) hN hps hpw) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.prime.meets (d := d+1) (μ := μ₁) (N := localThreshold h) (free := work) hw (by omega) hN hps hpw) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, ]; first | omega | (ring_nf; omega)) | omega | (simp [ht] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ht] <;> omega)
      on_goal -1 => (rintro pval μ₂ ⟨hpval,hpool,hkept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpval' : pval = (localPrime h : ℤ) := hpval
  have hseg₂ : Seg μ₂ dst (LightLocalCounts.values h) := by
    apply hseg.congr
    intro i hi
    have hi' : i < 6 := by simpa [LightLocalCounts.values] using hi
    exact hkept₂ _ (by omega)
  have hvread : μ₂ (dst+1) = (vertexCount (512*h) h : ℤ) := by
    simpa [LightLocalCounts.values] using hseg₂ 1 (by simp [LightLocalCounts.values])
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (vertexCount (512*h) h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hvread, ]; first | omega | (ring_nf; omega)) | omega | (simp [hvread] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hvread] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (numerator h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval', hnumEq, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpval', hnumEq] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpval', hnumEq] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := numerator h) (b := localPrime h) S.divide μ₂ hnumw) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := numerator h) (b := localPrime h) S.divide μ₂ hnumw) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval', ]; first | omega | (ring_nf; omega)) | omega | (simp [hpval'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpval'] <;> omega)
      on_goal -1 => (rintro cap μ₃ ⟨hcap,hmem₃⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  have hcap' : cap = (localBucketCap h : ℤ) := by simpa [hcapEq] using hcap
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+6) (localPrime h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval', ]; first | omega | (ring_nf; omega)) | omega | (simp [hpval'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpval'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+7) (localBucketCap h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcap', ]; first | omega | (ring_nf; omega)) | omega | (simp [hcap'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcap'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localPrime h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval', ]; first | omega | (ring_nf; omega)) | omega | (simp [hpval'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpval'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · simpa [values,LightLocalCounts.values] using
      ((hseg₂.snoc (localPrime h : ℤ)).snoc (localBucketCap h : ℤ))
  · intro a ha
    change Function.update (Function.update μ₂ (dst+6) _) (dst+7) _ a = μ a
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact (hkept₂ a ha.1).trans (hkept₁ a ⟨ha.1,by omega⟩)

def program : Program :=
  [body 1 9 14,LightLocalCounts.body 2,LightSubsetSetup.body 3 7 8,
    LightPascal.buildBody 4 5,fillBody,LightPascal.rowBody 6,LightArray.linearBody,
    powTableBody,LightSubsetAddress.rankBody 8,
    LightSelectedPrime.body 10 11,sqrtBody,LightPrimePool.body 12,
    LightPrimality.body 13,emodBody,LightSmallDivide.body]

def procs : Procs program 0 :=
  ⟨1,9,14,⟨2,3,4,5,6,7,8,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨10,11,rfl,⟨12,⟨13,rfl,rfl⟩,rfl⟩,rfl⟩,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {h dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+5 ≤ lim.depth)
    (hout : dst+8 ≤ work) (hspace : space work h ≤ lim.space)
    (hword : (word h : ℤ) ≤ lim.word) :
    Meets lim program 0 d [h,dst,work] μ (time h)
      (fun r μ' => r = (localPrime h : ℤ) ∧ Seg μ' dst (values h) ∧
        KeptBut μ μ' work dst 8) := procs.meets hw hd hout hspace hword

end ThreeSum.LightLocalParameters
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverInit (from Submission/Submission/ThreeSum/LightLocalCoverInit.lean) -/

/-!
# The complete local cover initialized from h and the original free pointer

The first eight header cells are the original local graph counts, prime,
and bucket cap. The next twelve contain computed dimensions and packed
pointers. The cover tables begin immediately after this fixed header.
-/

namespace ThreeSum.LightLocalCoverInit

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def base (free : ℕ) : ℕ := free+20

def values (free h : ℕ) : List ℤ :=
  LightLocalParameters.values h++LightLocalCoverMetadata.values (base free) h

def body (pParameters pMetadata pSetup : ℕ) : Stmt :=
  (Stmt.seq (
  .set 2 ((Expr.op Op.add (v 1 ) ( k 20))) ) (Stmt.seq (
  .call pParameters [v 0,v 1,v 2] 3 ) (Stmt.seq (
  .set 4 (M ((Expr.op Op.add (v 1 ) ( k 1)))) ) (Stmt.seq (
  .set 5 (M ((Expr.op Op.add (v 1 ) ( k 7)))) ) (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 1 ) ( k 8))) ) (Stmt.seq (
  .call pMetadata [v 0,v 3,v 4,v 2,v 6] 7 ) (Stmt.seq (
  .call pSetup [v 0,v 3,v 4,v 5,v 2] 8 ) (
  .set 0 (v 7)
))))))))

def time (h : ℕ) : ℕ := LightLocalParameters.time h+
  LightLocalCoverMetadata.time h+LightLocalCoverSetup.time h+100

def word (h : ℕ) : ℕ := LightLocalParameters.word h+LightLocalCoverSetup.word h

def space (free h : ℕ) : ℕ :=
  max (LightLocalParameters.space (base free) h) (LightLocalCoverLayout.space (base free) h)

structure Procs (P : Program) (pMain : ℕ) where
  pParameters : ℕ
  pMetadata : ℕ
  pSetup : ℕ
  parameters : LightLocalParameters.Procs P pParameters
  metadata : LightLocalCoverMetadata.Procs P pMetadata
  setup : LightLocalCoverSetup.Procs P pSetup
  main : P[pMain]? = some (body pParameters pMetadata pSetup)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {free h : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+9 ≤ lim.depth)
    (hspace : space free h ≤ lim.space) (hword : (word h : ℤ) ≤ lim.word) :
    Meets lim P pMain d [h,free] μ (time h)
      (fun r ν => r = (LightLocalCoverMetadata.nextFree (base free) h : ℤ) ∧
        Seg ν free (values free h) ∧
        Data ν h (maps (base free) h) (hist0 (base free) h)
          (hist1 (base free) h) (matrixPtr (base free) h) ∧
        ScheduleRows ν h (scheduleMaps (base free) h) ∧
        (∀ s : Occurrence h, ν (candidates (base free) h+s.val) = (candidateAt h s : ℤ)) ∧
        Kept μ ν free) := by
  have hpspace : LightLocalParameters.space (base free) h ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hcspace : LightLocalCoverLayout.space (base free) h ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hpword : (LightLocalParameters.word h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_right ..)).trans hword
  have hcword : (LightLocalCoverSetup.word h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_left ..)).trans hword
  have hwork : work (base free) h ≤ lim.space := (work_le_space _ _).trans hcspace
  have hbase : base free ≤ lim.space := by
    unfold work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr at hwork
    omega
  have hheaderSpace : free+20 ≤ lim.space := hbase
  have hbaseWord : (base free : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hbase).trans hw
  have hbaseWordZ : (free : ℤ)+20 ≤ lim.word := by simpa only [base,Nat.cast_add,Nat.cast_ofNat] using hbaseWord
  have hnext : LightLocalCoverMetadata.nextFree (base free) h ≤ lim.space :=
    (schedule_end_le_space _ _).trans hcspace
  have hnextWord : (LightLocalCoverMetadata.nextFree (base free) h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hnext).trans hw
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (base free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, base] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.parameters.meets (d := d+1) (μ := μ) (h := h) (dst := free) (work := base free) hw (by omega) (by unfold base; omega) hpspace hpword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.parameters.meets (d := d+1) (μ := μ) (h := h) (dst := free) (work := base free) hw (by omega) (by unfold base; omega) hpspace hpword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro prime μ₁ ⟨hprime,hparams,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hn : μ₁ (free+1) = (vertices h : ℤ) := by
    simpa [LightLocalParameters.values,LightLocalCounts.values,vertices,LocalMaskGraph.vertexCount,
      LocalCoverBounds.vertexCount] using hparams 1 (by simp [LightLocalParameters.values,LightLocalCounts.values])
  have hcap : μ₁ (free+7) = (localBucketCap h : ℤ) := by
    simpa [LightLocalParameters.values,LightLocalCounts.values] using
      hparams 7 (by simp [LightLocalParameters.values,LightLocalCounts.values])
  have hcapRead : μ₁ (((free : ℤ)+7).toNat) = (localBucketCap h : ℤ) := by
    have he : ((free : ℤ)+7).toNat = free+7 := by omega
    rw [he]
    exact hcap
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (vertices h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, hn, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, hn, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, hn, base] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localBucketCap h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, hcap, hcapRead, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, hcap, hcapRead, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, hcap, hcapRead, base] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free+8 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, base] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.metadata.meets (d := d+1) (μ := μ₁) (base := base free) (h := h) (dst := free+8) hw (by omega) (by unfold base; omega) hcspace hcword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.metadata.meets (d := d+1) (μ := μ₁) (base := base free) (h := h) (dst := free+8) hw (by omega) (by unfold base; omega) hcspace hcword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, hprime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, hprime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, hprime] <;> omega)
      on_goal -1 => (rintro next μ₂ ⟨hnextVal,hmeta,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hparams₂ : Seg μ₂ free (LightLocalParameters.values h) :=
    hparams.of_sameOutside hkeep₂ (Or.inl (by simp [LightLocalParameters.values,LightLocalCounts.values]))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.setup.meets (d := d+1) (μ := μ₂) (base := base free) (h := h) hw (by omega) hcspace hcword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.setup.meets (d := d+1) (μ := μ₂) (base := base free) (h := h) hw (by omega) hcspace hcword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, hprime, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, hprime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, hprime] <;> omega)
      on_goal -1 => (rintro schedule μ₃ ⟨hschedule,hdata,hrows,hcandidates,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have hparams₃ : Seg μ₃ free (LightLocalParameters.values h) := by
    apply hparams₂.congr
    intro i hi
    have hi' : i < 8 := by simpa [LightLocalParameters.values,LightLocalCounts.values] using hi
    exact hkeep₃ _ (by unfold base; omega)
  have hmeta₃ : Seg μ₃ (free+8) (LightLocalCoverMetadata.values (base free) h) := by
    apply hmeta.congr
    intro i hi
    have hi' : i < 12 := by simpa [LightLocalCoverMetadata.values] using hi
    exact hkeep₃ _ (by unfold base; omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightLocalCoverMetadata.nextFree (base free) h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, hnextVal, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, hnextVal] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, hnextVal] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,hdata,hrows,hcandidates,?_⟩
  · apply seg_append.mpr
    exact ⟨hparams₃,by simpa [LightLocalParameters.values,LightLocalCounts.values] using hmeta₃⟩
  · intro a ha
    change μ₃ a=μ a
    rw [hkeep₃ _ (by unfold base; omega),hkeep₂ _ (by omega),
      hkeep₁ _ ⟨by unfold base; omega,Or.inl ha⟩]

/-- Keep the original 36-procedure cover table at indices 0 through 35. -/
def program : Program := LightLocalCoverSetup.program++
  [LightLocalParameters.body 37 45 50,LightLocalCounts.body 38,LightSubsetSetup.body 39 43 44,
    LightPascal.buildBody 40 41,fillBody,LightPascal.rowBody 42,LightArray.linearBody,
    powTableBody,LightSubsetAddress.rankBody 44,LightSelectedPrime.body 46 47,sqrtBody,
    LightPrimePool.body 48,LightPrimality.body 49,emodBody,LightSmallDivide.body,
    LightLocalCoverMetadata.body 1 2,body 36 51 0]

def setupProcs : LightLocalCoverSetup.Procs program 0 :=
  ⟨1,2,3,rfl,rfl,⟨31,8,32,33,34,35,4,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨5,24,29,⟨6,⟨7,12,19,⟨8,9,10,11,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,8,14,15,16,17,18,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨20,11,21,22,23,18,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,
      ⟨18,25,28,rfl,⟨26,21,27,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,⟨30,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def programProcs : Procs program 52 :=
  ⟨36,51,0,⟨37,45,50,⟨38,39,40,41,42,43,44,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨46,47,rfl,⟨48,⟨49,rfl,rfl⟩,rfl⟩,rfl⟩,rfl,rfl⟩,
    ⟨1,2,rfl,rfl,rfl⟩,setupProcs,rfl⟩

end ThreeSum.LightLocalCoverInit
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverRetention (from Submission/Submission/ThreeSum/LightLocalCoverRetention.lean) -/

/-! # Retained local-cover tables survive reuse of the returned free region -/

namespace ThreeSum.LightLocalCoverRetention

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout LightLocalCoverMetadata

set_option maxHeartbeats 1000000

theorem base_le_nextFree (base h : ℕ) : base ≤ nextFree base h := by
  unfold nextFree scheduleMaps work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr
    LightCoverGreedy.total
  omega

theorem table_ends_le (base h : ℕ) :
    maps base h+rows h*(2*(512*h)) ≤ nextFree base h ∧
    hist0 base h+rows h*localPrime h ≤ nextFree base h ∧
    hist1 base h+rows h*localPrime h ≤ nextFree base h ∧
    matrixPtr base h+rows h*cols h ≤ nextFree base h ∧
    candidates base h+scheduleSize h ≤ nextFree base h := by
  unfold nextFree scheduleMaps candidates work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr
    LightCoverGreedy.total LightCoverGreedy.out
  omega

theorem data_of_kept {μ ν : ℕ → ℤ} {base h : ℕ}
    (H : Data μ h (maps base h) (hist0 base h) (hist1 base h) (matrixPtr base h))
    (K : Kept μ ν (nextFree base h)) :
    Data ν h (maps base h) (hist0 base h) (hist1 base h) (matrixPtr base h) := by
  obtain ⟨hm,hl,hr,hx,_⟩ := table_ends_le base h
  exact H.of_kept K hm hl hr hx

theorem rows_of_kept {μ ν : ℕ → ℤ} {base h : ℕ}
    (H : ScheduleRows μ h (scheduleMaps base h))
    (K : Kept μ ν (nextFree base h)) :
    ScheduleRows ν h (scheduleMaps base h) := by
  intro s hs i hi
  have hm := Nat.mul_le_mul_right (2*(512*h)) (show s+1 ≤ scheduleSize h by omega)
  simp only [Nat.add_mul,one_mul] at hm
  rw [K _ (by unfold nextFree; omega),K _ (by unfold nextFree; omega)]
  exact H s hs i hi

theorem indices_of_kept {μ ν : ℕ → ℤ} {base h : ℕ}
    (H : ∀ s : Occurrence h, μ (candidates base h+s.val) = (candidateAt h s : ℤ))
    (K : Kept μ ν (nextFree base h)) :
    ∀ s : Occurrence h, ν (candidates base h+s.val) = (candidateAt h s : ℤ) := by
  intro s
  have he := (table_ends_le base h).2.2.2.2
  rw [K _ (by have hs := s.isLt; omega)]
  exact H s

theorem header_of_kept {μ ν : ℕ → ℤ} {free h : ℕ}
    (H : Seg μ free (LightLocalCoverInit.values free h))
    (K : Kept μ ν (nextFree (LightLocalCoverInit.base free) h)) :
    Seg ν free (LightLocalCoverInit.values free h) := by
  have he : free+20 ≤ nextFree (LightLocalCoverInit.base free) h :=
    base_le_nextFree (LightLocalCoverInit.base free) h
  apply H.congr
  intro i hi
  have hi' : i < 20 := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,values] using hi
  exact K _ (by omega)

theorem nextFree_le_space (base h : ℕ) : nextFree base h ≤ space base h :=
  schedule_end_le_space base h

end ThreeSum.LightLocalCoverRetention
end

section
/-! unit: Submission.ThreeSum.LightReportingAffine (from Submission/Submission/ThreeSum/LightReportingAffine.lean) -/

/-! # Costed affine scans used to form reporting child-prefix masks -/

namespace ThreeSum.LightReportingAffine

open Light ThreeSum.LightArray

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  pass 5 (v 2) (v 1) ((Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (v 4 ) ( M ((Expr.op Op.add (v 0 ) ( v 5))))))))

def time (n : ℕ) : ℕ := 23*n+6

theorem meets {p src dst n : ℕ} {b c : ℤ} {μ : ℕ → ℤ}
    (hp : P[p]? = some body)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : SourceSafe src dst n)
    (hmul : ∀ i < n, |c*μ (src+i)| ≤ lim.word)
    (hsum : ∀ i < n, |b+c*μ (src+i)| ≤ lim.word) :
    Meets lim P p d [src,dst,n,b,c] μ (time n)
      (fun _ μ' => (∀ i < n, μ' (dst+i) = b+c*μ (src+i)) ∧ SameOutside μ μ' dst n) := by
  refine .of_body hp (Ends.pass (fun i => b+c*μ (src+i))
    (fun i hi => ?_) ⟨fun i hi => wrote_done (f := fun i => b+c*μ (src+i)) hi,
      by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩ hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  have hr := source_read (μ := μ) (f := fun i => b+c*μ (src+i)) hsep hi
  have hm := abs_le.mp (hmul i hi)
  have hs := abs_le.mp (hsum i hi)
  ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr] <;> omega)

def program : Program := [body]

theorem program_meets {src dst n : ℕ} {b c : ℤ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : SourceSafe src dst n)
    (hmul : ∀ i < n, |c*μ (src+i)| ≤ lim.word)
    (hsum : ∀ i < n, |b+c*μ (src+i)| ≤ lim.word) :
    Meets lim program 0 d [src,dst,n,b,c] μ (time n)
      (fun _ μ' => (∀ i < n, μ' (dst+i) = b+c*μ (src+i)) ∧ SameOutside μ μ' dst n) :=
  meets rfl hw hsrc hdst hsep hmul hsum

end ThreeSum.LightReportingAffine
end

section
/-! unit: Submission.ThreeSum.LightRadixRows (from Submission/Submission/ThreeSum/LightRadixRows.lean) -/

/-!
# Costed Cartesian rows for positional keys

For every local key, an actual affine scan writes one entire row of extended
keys. The arrays contain the complete product list, including equal integer
keys attached to different original records. No division or decoding loop is
used to locate Cartesian coordinates at runtime.
-/

namespace ThreeSum.LightRadixRows

open Light RadixKeyLists

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def body (pAffine : ℕ) : Stmt :=
  .for 6 (v 3)
    (.call pAffine [v 1,(Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (v 6 ) ( v 4)))),v 4,M ((Expr.op Op.add (v 0 ) ( v 6))),v 5] 7)

def time (m n : ℕ) : ℕ := m*(LightReportingAffine.time n+100)+20
def word (p U V : ℕ) : ℕ := U+p*V+p+1

def Inv (μ : ℕ → ℤ) (srcBase srcPrev dst p : ℕ) (base prev : List ℤ)
    (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [srcBase,srcPrev,dst,base.length,prev.length,p,j,r],ν⟩ ∧
    Seg ν dst (step (p : ℤ) (base.take j) prev) ∧
    SameOutside μ ν dst (base.length*prev.length)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pAffine srcBase srcPrev dst p U V : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some (body pAffine))
    (haffine : P[pAffine]? = some LightReportingAffine.body)
    (base prev : List ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hbaseEnd : srcBase+base.length ≤ dst) (hprevEnd : srcPrev+prev.length ≤ dst)
    (hspace : dst+base.length*prev.length ≤ lim.space)
    (hword : (word p U V : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hbaseRead : Seg μ srcBase base) (hprevRead : Seg μ srcPrev prev)
    (hbaseBound : ∀ x ∈ base, |x| ≤ (U : ℤ))
    (hprevBound : ∀ y ∈ prev, |y| ≤ (V : ℤ)) :
    Meets lim P pMain d [srcBase,srcPrev,dst,base.length,prev.length,p] μ
      (time base.length prev.length)
      (fun _ ν => Seg ν dst (step (p : ℤ) base prev) ∧
        SameOutside μ ν dst (base.length*prev.length)) := by
  have hbudget (n : ℕ) (hn : n ≤ word p U V) : (n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hn).trans hword
  have hpWord := hbudget p (by unfold word; omega)
  have hsumWord := hbudget (U+p*V) (by unfold word; omega)
  have hmulWord := hbudget (p*V) (by unfold word; omega)
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ srcBase srcPrev dst p base prev) base.length
    (LightReportingAffine.time prev.length+75) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal]
      change frame [(srcBase : ℤ),srcPrev,dst,base.length,prev.length,p,0] =
        frame ([(srcBase : ℤ),srcPrev,dst,base.length,prev.length,p,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · simp [step]
  case round =>
    rintro j _ hj _ ⟨r,ν,rfl,hout,hkeep⟩
    have hend : j*prev.length+prev.length ≤ base.length*prev.length := by
      calc
        j*prev.length+prev.length = (j+1)*prev.length := by ring
        _ ≤ base.length*prev.length := Nat.mul_le_mul_right prev.length (by omega)
    have hjProd : (j : ℤ)*(prev.length : ℤ) ≤ lim.word := by
      have hh : j*prev.length ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (j : ℤ)*(prev.length : ℤ) ≤ lim.space).trans hw
    have hrowAddr : (dst : ℤ)+(j : ℤ)*(prev.length : ℤ) ≤ lim.word := by
      have hh : dst+j*prev.length ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (dst : ℤ)+(j : ℤ)*(prev.length : ℤ) ≤ lim.space).trans hw
    have hreadBase : ν (srcBase+j)=base[j] :=
      (hkeep _ (Or.inl (by omega))).trans (hbaseRead j hj)
    have hreadPrev (i : ℕ) (hi : i < prev.length) : ν (srcPrev+i)=prev[i] :=
      (hkeep _ (Or.inl (by omega))).trans (hprevRead i hi)
    have hkey := hbaseBound _ (List.getElem_mem hj)
    have hmul : ∀ i < prev.length, |(p : ℤ)*ν (srcPrev+i)| ≤ lim.word := by
      intro i hi
      rw [hreadPrev i hi,abs_mul,Int.abs_natCast]
      exact (mul_le_mul_of_nonneg_left (hprevBound _ (List.getElem_mem hi))
        (Int.natCast_nonneg _)).trans (by simpa only [Nat.cast_mul] using hmulWord)
    have hsum : ∀ i < prev.length, |base[j]+(p : ℤ)*ν (srcPrev+i)| ≤ lim.word := by
      intro i hi
      have hv : |(p : ℤ)*ν (srcPrev+i)| ≤ (p : ℤ)*V := by
        rw [hreadPrev i hi,abs_mul,Int.abs_natCast]
        exact mul_le_mul_of_nonneg_left (hprevBound _ (List.getElem_mem hi))
          (Int.natCast_nonneg _)
      exact (abs_add_le _ _).trans ((add_le_add hkey hv).trans
        (by simpa only [Nat.cast_add,Nat.cast_mul] using hsumWord))
    have hc := LightReportingAffine.meets (d := d+1) (src := srcPrev)
      (dst := dst+j*prev.length) (n := prev.length) (b := base[j]) (c := (p : ℤ))
      haffine hw (by omega) (by omega) (Or.inr (Or.inl (by omega))) hmul hsum
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadBase, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadBase, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadBase, LightReportingAffine.time] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hrow,hrowKeep⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,result,ν₁,by simp [update_frame_setLocal],?_,?_⟩
    · rw [step_take_succ _ _ _ hj]
      have hlen : (step (p : ℤ) (base.take j) prev).length=j*prev.length := by
        rw [step_length,List.length_take,min_eq_left (Nat.le_of_lt hj)]
      apply seg_append.mpr
      constructor
      · exact hout.of_sameOutside hrowKeep (Or.inl (by rw [hlen]))
      · rw [hlen]
        intro i hi
        have hi' : i < prev.length := by simpa only [List.length_map] using hi
        rw [List.getElem_map,hrow i hi',hreadPrev i hi']
    · intro a ha
      exact (hrowKeep a (by omega)).trans (hkeep a ha)
  case done =>
    rintro _ _ ⟨r,ν,rfl,hout,hkeep⟩
    exact ⟨by simpa only [List.take_length] using hout,hkeep⟩
  case bound =>
    rintro j _ hj _ ⟨r,ν,rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1,LightReportingAffine.body]

theorem program_meets {srcBase srcPrev dst p U V : ℕ} {μ : ℕ → ℤ}
    (base prev : List ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hbaseEnd : srcBase+base.length ≤ dst) (hprevEnd : srcPrev+prev.length ≤ dst)
    (hspace : dst+base.length*prev.length ≤ lim.space)
    (hword : (word p U V : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hbaseRead : Seg μ srcBase base) (hprevRead : Seg μ srcPrev prev)
    (hbaseBound : ∀ x ∈ base, |x| ≤ (U : ℤ))
    (hprevBound : ∀ y ∈ prev, |y| ≤ (V : ℤ)) :
    Meets lim program 0 d [srcBase,srcPrev,dst,base.length,prev.length,p] μ
      (time base.length prev.length)
      (fun _ ν => Seg ν dst (step (p : ℤ) base prev) ∧
        SameOutside μ ν dst (base.length*prev.length)) :=
  meets rfl rfl base prev hw hbaseEnd hprevEnd hspace hword hd hbaseRead hprevRead
    hbaseBound hprevBound

theorem time_bound (m n : ℕ) : time m n ≤ 130*(m+1)*(n+1) := by
  unfold time LightReportingAffine.time
  nlinarith

theorem time_bound_product (m n : ℕ) (hn : 0 < n) : time m n ≤ 130*m*n+20 := by
  unfold time LightReportingAffine.time
  have hmn : m ≤ m*n := Nat.le_mul_of_pos_right m hn
  nlinarith

end ThreeSum.LightRadixRows
end

section
/-! unit: Submission.ThreeSum.LightRadixKeys (from Submission/Submission/ThreeSum/LightRadixKeys.lean) -/

/-!
# Complete positional-key product construction

The three fixed procedures build every product stage. Each stage has a
computed length header followed by its literal key array. The recursive
caller reads the previous header and appends Cartesian rows. Its final
array contains every record sequence, retaining repeated keys.
-/

namespace ThreeSum.LightRadixKeys

open Light RadixKeyLists

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def offset (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => offset m j+1+m^j

theorem le_offset (m j : ℕ) : j ≤ offset m j := by
  induction j with
  | zero => simp [offset]
  | succ j ih => rw [offset]; omega

def space (dst m j : ℕ) : ℕ := dst+offset m j+1+m^j
def word (p U j : ℕ) : ℕ := LightRadixRows.word p U (U*(p+1)^j)

def time (m : ℕ) : ℕ → ℕ
  | 0 => 50
  | j+1 => time m j+LightRadixRows.time m (m^j)+200

theorem space_step (dst m j : ℕ) : space dst m j ≤ space dst m (j+1) := by
  unfold space
  rw [offset]
  omega

theorem word_mono {p U j k : ℕ} (hj : j ≤ k) : word p U j ≤ word p U k := by
  have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ p+1) hj
  have hv := Nat.mul_le_mul_left U hpow
  have hpv := Nat.mul_le_mul_left p hv
  unfold word LightRadixRows.word
  omega

theorem space_bound (dst m J : ℕ) (hm : 1 ≤ m) :
    space dst m J ≤ dst+(J+1)*(m^J+1) := by
  have haux : ∀ j, j ≤ J → offset m j ≤ j*(m^J+1) := by
    intro j
    induction j with
    | zero => simp [offset]
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have hp := Nat.pow_le_pow_right hm (show j ≤ J by omega)
      rw [offset]
      nlinarith
  have hh := haux J le_rfl
  unfold space
  nlinarith

theorem time_bound (m J : ℕ) (hm : 1 ≤ m) :
    time m J ≤ 300*(J+1)*(m^J+1) := by
  have haux : ∀ j, j ≤ J → time m j ≤ 50+j*(130*m^J+220) := by
    intro j
    induction j with
    | zero => simp [time]
    | succ j ih =>
      intro hj
      have ht := ih (by omega)
      have hr := LightRadixRows.time_bound_product m (m^j) (Nat.pow_pos (by omega))
      have hp := Nat.pow_le_pow_right hm hj
      rw [pow_succ'] at hp
      have hp' := Nat.mul_le_mul_left 130 hp
      rw [time]
      nlinarith
  have hh := haux J le_rfl
  have he : 300*(J+1)*(m^J+1) =
      50+J*(130*m^J+220)+(170*J*m^J+80*J+300*m^J+250) := by ring
  rw [he]
  omega

/-- Source local keys and count, product length, radix, first output cell. -/
def body (pSelf pRows : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 2)))
    ((Stmt.seq (.call pSelf [v 0,v 1,(Expr.op Op.sub (v 2 ) ( k 1)),v 3,v 4] 5 ) (Stmt.seq (
      .set 6 (M (v 5)) ) (Stmt.seq (
      .set 7 ((Expr.op Op.add (Expr.op Op.add (v 5 ) ( k 1 )) ( v 6))) ) (Stmt.seq (
      .store (v 7) ((Expr.op Op.mul (v 1 ) ( v 6))) ) (Stmt.seq (
      .call pRows [v 0,(Expr.op Op.add (v 5 ) ( k 1)),(Expr.op Op.add (v 7 ) ( k 1)),v 1,v 6,v 3] 8 ) (
      .set 0 (v 7))))))))
    ((Stmt.seq (.store (v 4) (k 1) ) (Stmt.seq ( .store ((Expr.op Op.add (v 4 ) ( k 1))) (k 0) ) ( .set 0 (v 4)))))

variable {lim : Limits} {P : Program}

theorem meets {pMain pRows pAffine src dst p U : ℕ}
    (hmain : P[pMain]? = some (body pMain pRows))
    (hrows : P[pRows]? = some (LightRadixRows.body pAffine))
    (haffine : P[pAffine]? = some LightReportingAffine.body)
    (base : List ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+base.length ≤ dst) (hm : 0 < base.length)
    (hbound : ∀ x ∈ base, |x| ≤ (U : ℤ)) :
    ∀ J d : ℕ, ∀ μ : ℕ → ℤ,
      space dst base.length J ≤ lim.space → (word p U J : ℤ) ≤ lim.word →
      d+J+2 ≤ lim.depth → Seg μ src base →
      Meets lim P pMain d [src,base.length,J,p,dst] μ (time base.length J)
        (fun r ν => r = ((dst+offset base.length J : ℕ) : ℤ) ∧
          ν (dst+offset base.length J) = ((base.length^J : ℕ) : ℤ) ∧
          Seg ν (dst+offset base.length J+1) (values (p : ℤ) base J) ∧ Kept μ ν dst) := by
  intro J
  induction J with
  | zero =>
    intro d μ hspace hword hd hread
    have hs : dst+2 ≤ lim.space := by
      simp only [space,offset,pow_zero,Nat.add_zero] at hspace
      omega
    apply Meets.of_body hmain
    unfold body time
    refine Ends.iteLast (fun h => False.elim (by simpa using h)) (fun _ => ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp [offset],?_,?_,?_⟩
    · simp [offset,Function.update_of_ne (by omega : dst ≠ dst+1)]
    · simp [values,offset,seg_cons]
    · intro a ha
      simp only [State.mem]
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  | succ J ih =>
    intro d μ hspace hword hd hread
    let old := dst+offset base.length J
    let next := old+1+base.length^J
    have hnext : next = dst+offset base.length (J+1) := by dsimp [next,old,offset]; omega
    have hs : next+1+base.length^(J+1) ≤ lim.space := by rw [hnext]; exact hspace
    have hJ : J+1 ≤ offset base.length (J+1) := le_offset _ _
    have hn : 0 < base.length^J := Nat.pow_pos hm
    have hrowWord : (LightRadixRows.word p U (U*(p+1)^J) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (word_mono (p := p) (U := U) (Nat.le_succ J))).trans hword
    have hpWord : (p : ℤ) ≤ lim.word := by
      exact (Int.ofNat_le.mpr (show p ≤ word p U (J+1) by
        unfold word LightRadixRows.word; omega)).trans hword
    have hprod : (base.length : ℤ)*((base.length^J : ℕ) : ℤ) ≤ lim.word := by
      have hh : base.length*base.length^J ≤ lim.space := by rw [← pow_succ']; omega
      exact (by exact_mod_cast hh : (base.length : ℤ)*((base.length^J : ℕ) : ℤ) ≤ lim.space).trans hw
    apply Meets.of_body hmain
    unfold body time
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((ih (d+1) μ ((space_step dst base.length J).trans hspace) hrowWord (by omega) hread) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (ih (d+1) μ ((space_step dst base.length J).trans hspace) hrowWord (by omega) hread) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightRadixRows.time, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightRadixRows.time, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightRadixRows.time, LightReportingAffine.time] <;> omega)
      on_goal -1 => (rintro r ν₀ ⟨hresult,hheader,hprev,hkeep₀⟩; try with_unfolding_none refine Ends.skip ?_))
    have hr : r = (old : ℤ) := hresult
    have hh : ν₀ old = ((base.length^J : ℕ) : ℤ) := hheader
    have hpowerNonneg : (0 : ℤ) ≤ (base.length : ℤ)^J := by positivity
    have hprodInt : (base.length : ℤ)*(base.length : ℤ)^J ≤ lim.word := by
      simpa only [Nat.cast_pow] using hprod
    have hprodNonneg : (0 : ℤ) ≤ (base.length : ℤ)*(base.length : ℤ)^J := by positivity
    have hnextWord : (old : ℤ)+1+(base.length : ℤ)^J ≤ lim.word := by
      have hnat : next ≤ lim.space := by omega
      simpa only [next,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using
        (Int.ofNat_le.mpr hnat).trans hw
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (base.length^J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, hh, LightRadixRows.time, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, hh, LightRadixRows.time, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, hh, LightRadixRows.time, LightReportingAffine.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (next : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, hh, next, LightRadixRows.time, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, hh, next, LightRadixRows.time, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, hh, next, LightRadixRows.time, LightReportingAffine.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen next (base.length^(J+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_succ', LightRadixRows.time, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [pow_succ', LightRadixRows.time, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, pow_succ', LightRadixRows.time, LightReportingAffine.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    let ν₁ := Function.update ν₀ next ((base.length^(J+1) : ℕ) : ℤ)
    have hprev₁ : Seg ν₁ (old+1) (values (p : ℤ) base J) := by
      apply hprev.update_out
      right
      rw [values_length]
    have hbase₁ : Seg ν₁ src base := by
      intro i hi
      change Function.update ν₀ next _ (src+i) = _
      rw [Function.update_of_ne (by dsimp [next,old]; omega),hkeep₀ _ (by omega)]
      exact hread i hi
    have hsRows : next+1+base.length*(values (p : ℤ) base J).length ≤ lim.space := by
      rw [values_length,← pow_succ']
      exact hs
    have hc := LightRadixRows.meets (d := d+1) (μ := ν₁) (srcBase := src)
      (srcPrev := old+1) (dst := next+1) (p := p) (U := U) (V := U*(p+1)^J)
      hrows haffine base (values (p : ℤ) base J) hw (by dsimp [next,old]; omega)
      (by rw [values_length]; dsimp [next]; omega) hsRows hrowWord (by omega)
      hbase₁ hprev₁ hbound (values_bounded p U base hbound J)
    simp only [values_length] at hc
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, values_length, hr, LightRadixRows.time, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [values_length, hr, LightRadixRows.time, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, values_length, hr, LightRadixRows.time, LightReportingAffine.time] <;> omega)
      on_goal -1 => (rintro result ν₂ ⟨hvalues,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (next : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightRadixRows.time, LightReportingAffine.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightRadixRows.time, LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightRadixRows.time, LightReportingAffine.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp [hnext],?_,?_,?_⟩
    · change ν₂ (dst+offset base.length (J+1)) = _
      rw [← hnext,hkeep₁ _ (Or.inl (by omega))]
      exact Function.update_self ..
    · change Seg ν₂ (dst+offset base.length (J+1)+1) _
      rw [← hnext]
      exact hvalues
    · intro a ha
      change ν₂ a = μ a
      rw [hkeep₁ _ (Or.inl (by dsimp [next,old]; omega))]
      change Function.update ν₀ next _ a = μ a
      rw [Function.update_of_ne (by dsimp [next,old]; omega)]
      exact hkeep₀ a ha

def program : Program := [body 0 1,LightRadixRows.body 2,LightReportingAffine.body]

theorem program_meets {src dst p U J d : ℕ} {μ : ℕ → ℤ}
    (base : List ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+base.length ≤ dst) (hm : 0 < base.length)
    (hbound : ∀ x ∈ base, |x| ≤ (U : ℤ))
    (hspace : space dst base.length J ≤ lim.space) (hword : (word p U J : ℤ) ≤ lim.word)
    (hd : d+J+2 ≤ lim.depth) (hread : Seg μ src base) :
    Meets lim program 0 d [src,base.length,J,p,dst] μ (time base.length J)
      (fun r ν => r = ((dst+offset base.length J : ℕ) : ℤ) ∧
        ν (dst+offset base.length J) = ((base.length^J : ℕ) : ℤ) ∧
        Seg ν (dst+offset base.length J+1) (values (p : ℤ) base J) ∧ Kept μ ν dst) :=
  meets rfl rfl rfl base hw hsrc hm hbound J d μ hspace hword hd hread

end ThreeSum.LightRadixKeys
end

section
/-! unit: Submission.ThreeSum.LightGlobalKeys (from Submission/Submission/ThreeSum/LightGlobalKeys.lean) -/

/-!
# From selected coefficient rows to every original global output key

The fixed program constructs the output-mask layer, all signed local keys,
and the full positional product. Its output is the literal occurrence-aware
`GlobalKeyEnumeration.globalKeys` array. No input key or mask table is assumed.
-/

namespace ThreeSum.LightGlobalKeys

open Light GlobalEncoding GlobalKeyEnumeration LocalHashMoments LocalCoverBounds
open LightSubsetAddress SubsetAddress

set_option maxHeartbeats 600000
set_option maxRecDepth 10000

/-- L, layer cardinality, schedule length, radix, block count, coefficient rows,
layer size, and first free address. Sizes are read from the parameter initializer. -/
def body (pEnum pLocal pGlobal : ℕ) : Stmt :=
  (Stmt.seq (
  .set 8 ((Expr.op Op.mul (v 2 ) ( v 6))) ) (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 7 ) ( v 6))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 9 ) ( v 8))) ) (Stmt.seq (
  .call pEnum [v 0,v 1,v 7,v 10] 11 ) (Stmt.seq (
  .call pLocal [v 0,v 7,v 11,v 5,v 2,v 9,v 10] 12 ) (
  .call pGlobal [v 9,v 8,v 4,v 3,v 10] 0
))))))

def localCount (h : ℕ) : ℕ := scheduleSize h*outputCount (512*h) h
def scratch (free h : ℕ) : ℕ := free+outputCount (512*h) h+localCount h

def space (free h J : ℕ) : ℕ :=
  max (LightLocalKeyRow.space (scratch free h) (512*h) (outputCount (512*h) h))
    (LightRadixKeys.space (scratch free h) (localCount h) J)

def word (h J : ℕ) : ℕ := 2^(512*h+1)+
  LightLocalKeys.word (512*h) (localPrime h) (scheduleSize h)+
  LightRadixKeys.word (localPrime h) (512*h*localPrime h) J+J+512

def time (h J : ℕ) : ℕ := LightSubsetEnumerationSetup.time (512*h) (2*h)+
  LightLocalKeys.time (512*h) (outputCount (512*h) h) (scheduleSize h)+
  LightRadixKeys.time (localCount h) J+200

private theorem sum_parts (a b c j : ℕ) :
    a ≤ a+b+c+j+512 ∧ b ≤ a+b+c+j+512 ∧
    c ≤ a+b+c+j+512 ∧ j ≤ a+b+c+j+512 := by omega

private theorem word_parts (h J : ℕ) :
    2^(512*h+1) ≤ word h J ∧
    LightLocalKeys.word (512*h) (localPrime h) (scheduleSize h) ≤ word h J ∧
    LightRadixKeys.word (localPrime h) (512*h*localPrime h) J ≤ word h J ∧
    J ≤ word h J :=
  sum_parts _ _ _ _

private theorem int_mul_le_word {a b c : ℕ} {w : ℤ}
    (hab : a*b ≤ c) (hc : (c : ℤ) ≤ w) : (a : ℤ)*(b : ℤ) ≤ w := by
  exact (show (a : ℤ)*(b : ℤ) ≤ (c : ℤ) by
    simpa only [Nat.cast_mul] using Int.ofNat_le.mpr hab).trans hc

theorem localCount_pos (h : ℕ) : 0 < localCount h := by
  apply Nat.mul_pos
  · unfold scheduleSize scheduleLength
    positivity
  · exact Nat.choose_pos (by omega)

theorem localKeys_length (h : ℕ) : (localKeys h).length=localCount h := by
  simp [localKeys,localRecords_length,localCount]

structure Procs (P : Program) (pMain : ℕ) where
  pEnum : ℕ
  pPowers : ℕ
  pLayer : ℕ
  pLocal : ℕ
  pGlobal : ℕ
  pRows : ℕ
  pAffine : ℕ
  main : P[pMain]? = some (body pEnum pLocal pGlobal)
  enum : P[pEnum]? = some (LightSubsetEnumerationSetup.body pPowers pLayer)
  powers : P[pPowers]? = some powTableBody
  layer : P[pLayer]? = some (LightSubsetEnumeration.body pLayer)
  locals : LightLocalKeys.Procs P pLocal
  globalProc : P[pGlobal]? = some (LightRadixKeys.body pGlobal pRows)
  rows : P[pRows]? = some (LightRadixRows.body pAffine)
  affine : P[pAffine]? = some LightReportingAffine.body

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets_with_masks {pMain h J maps free : ℕ} {μ : ℕ → ℤ} (S : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+J+5 ≤ lim.depth)
    (hspace : space free h J ≤ lim.space) (hword : (word h J : ℤ) ≤ lim.word)
    (hmaps : maps+scheduleSize h*(2*(512*h)) ≤ free)
    (hreadFalse : ∀ j < scheduleSize h, ∀ i < 512*h,
      μ (maps+j*(2*(512*h))+i)=(BlockCoefficientRows.mapRow h false j i : ℤ))
    (hreadTrue : ∀ j < scheduleSize h, ∀ i < 512*h,
      μ (maps+j*(2*(512*h))+512*h+i)=(BlockCoefficientRows.mapRow h true j i : ℤ)) :
    Meets lim P pMain d [512*h,2*h,scheduleSize h,localPrime h,J,maps,
      outputCount (512*h) h,free] μ (time h J)
      (fun r ν => r=((scratch free h+LightRadixKeys.offset (localCount h) J : ℕ) : ℤ) ∧
        ν (scratch free h+LightRadixKeys.offset (localCount h) J)=((localCount h^J : ℕ) : ℤ) ∧
        Seg ν (scratch free h+LightRadixKeys.offset (localCount h) J+1) (globalKeys h J) ∧
        (∀ i < outputCount (512*h) h,
          ν (free+i)=(LocalMaskGraph.maskAt (512*h) (2*h) i : ℤ)) ∧
        Kept μ ν free) := by
  let n := outputCount (512*h) h
  let m := localCount h
  let dst := free+n
  let work := scratch free h
  have hwork : work=dst+m := rfl
  have hlspace : LightLocalKeyRow.space work (512*h) n ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hgspace : LightRadixKeys.space work m J ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hs : work+512*h+2*n+(512*h+1) ≤ lim.space := hlspace
  have hbudget (x : ℕ) (hx : x ≤ word h J) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hpword := hbudget (2^(512*h+1)) (word_parts h J).1
  have hlword := hbudget (LightLocalKeys.word (512*h) (localPrime h) (scheduleSize h)) (word_parts h J).2.1
  have hgword := hbudget (LightRadixKeys.word (localPrime h) (512*h*localPrime h) J) (word_parts h J).2.2.1
  have hJword := hbudget J (word_parts h J).2.2.2
  have hcount := localCount_pos h
  have hlen : (localKeys h).length=m := localKeys_length h
  have hprodWord : (scheduleSize h : ℤ)*(n : ℤ) ≤ lim.word := by
    have hh : scheduleSize h*n ≤ lim.space := by change m ≤ lim.space; omega
    exact int_mul_le_word hh hw
  have hprodNonneg : (0 : ℤ) ≤ (scheduleSize h : ℤ)*(n : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hprodWord' : (scheduleSize h : ℤ)*(outputCount (512*h) h : ℤ) ≤ lim.word := hprodWord
  have hprodNonneg' : (0 : ℤ) ≤ (scheduleSize h : ℤ)*(outputCount (512*h) h : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hproduct : (scheduleSize h : ℤ)*(outputCount (512*h) h : ℤ)=(m : ℤ) := by
    simp only [m,localCount,Nat.cast_mul]
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (scheduleSize h*outputCount (512*h) h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dst, n, ]; first | omega | (ring_nf; omega)) | omega | (simp [dst, n] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, dst, n] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hwork, hproduct, ]; first | omega | (ring_nf; omega)) | omega | (simp [hwork, hproduct] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hwork, hproduct] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have he := LightSubsetEnumerationSetup.meets (d := d+1) (μ := μ)
    (L := 512*h) (k := 2*h) (dst := free) (work := work)
    S.enum S.powers S.layer hw (by omega) hpword (by omega)
    (by change free+n ≤ work; dsimp [dst] at hwork; omega) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcountVal,hmasks,hpowers,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hc : count=(n : ℤ) := hcountVal
  have hmRead (i : ℕ) (hi : i < n) : μ₁ (free+i)=(LocalMaskGraph.maskAt (512*h) (2*h) i : ℤ) := by
    have hi' : i < (enumerateLayer (512*h) (2*h)).length := by
      rw [enumerateLayer_length]
      exact hi
    have he := hmasks i (by simpa only [List.length_map] using hi')
    simpa only [LocalMaskGraph.maskAt,List.getD_eq_getElem _ _ hi',List.getElem_map] using he
  have hfi (j : ℕ) (hj : j < scheduleSize h) (i : ℕ) (hi : i < 512*h) :
      μ₁ (maps+j*(2*(512*h))+i)=(BlockCoefficientRows.mapRow h false j i : ℤ) := by
    have hh := Nat.mul_le_mul_right (2*(512*h)) (show j+1 ≤ scheduleSize h by omega)
    simp only [Nat.add_mul,one_mul] at hh
    rw [hkeep₁ _ ⟨by omega,Or.inl (by omega)⟩]
    exact hreadFalse j hj i hi
  have hti (j : ℕ) (hj : j < scheduleSize h) (i : ℕ) (hi : i < 512*h) :
      μ₁ (maps+j*(2*(512*h))+512*h+i)=(BlockCoefficientRows.mapRow h true j i : ℤ) := by
    have hh := Nat.mul_le_mul_right (2*(512*h)) (show j+1 ≤ scheduleSize h by omega)
    simp only [Nat.add_mul,one_mul] at hh
    rw [hkeep₁ _ ⟨by omega,Or.inl (by omega)⟩]
    exact hreadTrue j hj i hi
  have hl := LocalKeyArraySemantics.meets_original (d := d+1) (μ := μ₁)
    (h := h) (masks := free) (maps := maps) (dst := dst) (free := work) S.locals
    hw (by omega) hlspace le_rfl (by dsimp [dst]; omega) (by dsimp [localCount,m] at *; omega)
    hlword hmRead hfi hti
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, ]; first | omega | (ring_nf; omega)) | omega | (simp [hc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hc] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hkeys,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hg := LightRadixKeys.meets (src := dst) (dst := work) (p := localPrime h)
    (U := 512*h*localPrime h) S.globalProc S.rows S.affine (localKeys h) hw
    (by rw [hlen]; omega) (by rw [hlen]; exact hcount) (localKeys_bounded h)
    J (d+1) μ₂ (by simpa only [hlen] using hgspace) hgword (by omega) hkeys
  simp only [hlen] at hg
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hg _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hg ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m, ]; first | omega | (ring_nf; omega)) | omega | (simp [m] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, m] <;> omega)
      on_goal -1 => (rintro final μ₃ ⟨hresult,hheader,hglobal,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hresult,hheader,hglobal,?_,?_⟩
  · intro i hi
    change μ₃ (free+i)=(LocalMaskGraph.maskAt (512*h) (2*h) i : ℤ)
    rw [hkeep₃ _ (by dsimp [dst] at hwork; change i < n at hi; omega),
      hkeep₂ _ (by dsimp [dst]; change i < n at hi; omega)]
    exact hmRead i hi
  · intro a ha
    change μ₃ a=μ a
    rw [hkeep₃ _ (by omega),hkeep₂ _ (by dsimp [dst]; omega),
      hkeep₁ _ ⟨by omega,Or.inl ha⟩]

/-- The original key-only API remains unchanged. -/
theorem Procs.meets {pMain h J maps free : ℕ} {μ : ℕ → ℤ} (S : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+J+5 ≤ lim.depth)
    (hspace : space free h J ≤ lim.space) (hword : (word h J : ℤ) ≤ lim.word)
    (hmaps : maps+scheduleSize h*(2*(512*h)) ≤ free)
    (hreadFalse : ∀ j < scheduleSize h, ∀ i < 512*h,
      μ (maps+j*(2*(512*h))+i)=(BlockCoefficientRows.mapRow h false j i : ℤ))
    (hreadTrue : ∀ j < scheduleSize h, ∀ i < 512*h,
      μ (maps+j*(2*(512*h))+512*h+i)=(BlockCoefficientRows.mapRow h true j i : ℤ)) :
    Meets lim P pMain d [512*h,2*h,scheduleSize h,localPrime h,J,maps,
      outputCount (512*h) h,free] μ (time h J)
      (fun r ν => r=((scratch free h+LightRadixKeys.offset (localCount h) J : ℕ) : ℤ) ∧
        ν (scratch free h+LightRadixKeys.offset (localCount h) J)=((localCount h^J : ℕ) : ℤ) ∧
        Seg ν (scratch free h+LightRadixKeys.offset (localCount h) J+1) (globalKeys h J) ∧
        Kept μ ν free) := by
  exact (S.meets_with_masks hw hd hspace hword hmaps hreadFalse hreadTrue).mono le_rfl
    (fun _ _ ⟨hr,hc,hg,_,hk⟩ => ⟨hr,hc,hg,hk⟩)

def program : Program := [body 1 4 11,LightSubsetEnumerationSetup.body 2 3,powTableBody,
  LightSubsetEnumeration.body 3,LightLocalKeys.body 5 10,LightLocalKeyRow.body 6 7 9,
  fillBody,LightMaskHashes.body 2 8,LightOneHot.body 8,LightArray.linearBody,copyBody,
  LightRadixKeys.body 11 12,LightRadixRows.body 13,LightReportingAffine.body]

def programProcs : Procs program 0 :=
  ⟨1,2,3,4,11,12,13,rfl,rfl,rfl,rfl,⟨5,10,rfl,⟨6,7,2,8,9,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    rfl,rfl,rfl⟩

theorem program_length : program.length=14 := rfl

theorem time_bound (h J : ℕ) :
    time h J ≤ 2000*(512*h+1)*(outputCount (512*h) h+1)*(scheduleSize h+1)+
      300*(J+1)*(localCount h^J+1)+200 := by
  have he := LightSubsetEnumerationSetup.time_bound (512*h) (2*h)
  have hl := LightLocalKeys.time_bound (512*h) (outputCount (512*h) h) (scheduleSize h)
  have hg := LightRadixKeys.time_bound (localCount h) J (localCount_pos h)
  have hc : 800*(512*h+1)*(outputCount (512*h) h+1) ≤
      800*(512*h+1)*(outputCount (512*h) h+1)*(scheduleSize h+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  change LightSubsetEnumerationSetup.time (512*h) (2*h) ≤
    800*(512*h+1)*(outputCount (512*h) h+1) at he
  unfold time
  nlinarith

end ThreeSum.LightGlobalKeys
end

section
/-! unit: Submission.ThreeSum.LightCoverKeys (from Submission/Submission/ThreeSum/LightCoverKeys.lean) -/

/-!
# From h to the original local cover and all global output keys

The fixed host obtains every key-constructor parameter from the header
written by the actual local-cover initializer. The original schedule,
candidate histograms, metadata, and input prefix remain available afterwards.
-/

namespace ThreeSum.LightCoverKeys

open Light GlobalEncoding GlobalKeyEnumeration LocalCoverBounds
open LightLocalCoverTables LightLocalCoverLayout LightLocalCoverSchedule

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- h, global block count, and first free address. -/
def body (pCover pKeys : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCover [v 0,v 2] 3 ) (
  .call pKeys [M ((Expr.op Op.add (v 2 ) ( k 8))),M ((Expr.op Op.add (v 2 ) ( k 9))),M ((Expr.op Op.add (v 2 ) ( k 10))),
    M ((Expr.op Op.add (v 2 ) ( k 6))),v 1,M ((Expr.op Op.add (v 2 ) ( k 12))),M (v 2),v 3] 0
))

def afterCover (free h : ℕ) : ℕ :=
  LightLocalCoverMetadata.nextFree (LightLocalCoverInit.base free) h

def keyHeader (free h J : ℕ) : ℕ :=
  LightGlobalKeys.scratch (afterCover free h) h+LightRadixKeys.offset (LightGlobalKeys.localCount h) J

def time (h J : ℕ) : ℕ := LightLocalCoverInit.time h+LightGlobalKeys.time h J+200
def space (free h J : ℕ) : ℕ :=
  max (LightLocalCoverInit.space free h) (LightGlobalKeys.space (afterCover free h) h J)
def word (h J : ℕ) : ℕ := max (LightLocalCoverInit.word h) (LightGlobalKeys.word h J)

structure Procs (P : Program) (pMain : ℕ) where
  pCover : ℕ
  pKeys : ℕ
  cover : LightLocalCoverInit.Procs P pCover
  keys : LightGlobalKeys.Procs P pKeys
  main : P[pMain]? = some (body pCover pKeys)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets_with_masks {pMain h J free : ℕ} {μ : ℕ → ℤ} (S : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+J+11 ≤ lim.depth)
    (hspace : space free h J ≤ lim.space) (hword : (word h J : ℤ) ≤ lim.word) :
    Meets lim P pMain d [h,J,free] μ (time h J)
      (fun r ν => r=(keyHeader free h J : ℤ) ∧
        ν (keyHeader free h J)=((LightGlobalKeys.localCount h^J : ℕ) : ℤ) ∧
        Seg ν (keyHeader free h J+1) (globalKeys h J) ∧
        Seg ν free (LightLocalCoverInit.values free h) ∧
        Data ν h (maps (LightLocalCoverInit.base free) h)
          (hist0 (LightLocalCoverInit.base free) h) (hist1 (LightLocalCoverInit.base free) h)
          (matrixPtr (LightLocalCoverInit.base free) h) ∧
        ScheduleRows ν h (scheduleMaps (LightLocalCoverInit.base free) h) ∧
        (∀ s : Occurrence h, ν (candidates (LightLocalCoverInit.base free) h+s.val)=
          (candidateAt h s : ℤ)) ∧
        (∀ i < outputCount (512*h) h, ν (afterCover free h+i)=
          (LocalMaskGraph.maskAt (512*h) (2*h) i : ℤ)) ∧ Kept μ ν free) := by
  have hcspace : LightLocalCoverInit.space free h ≤ lim.space := (le_max_left _ _).trans hspace
  have hkspace : LightGlobalKeys.space (afterCover free h) h J ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hcword : (LightLocalCoverInit.word h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hkword : (LightGlobalKeys.word h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hbaseNext : free+20 ≤ afterCover free h :=
    LightLocalCoverRetention.base_le_nextFree (LightLocalCoverInit.base free) h
  have hnextSpace : afterCover free h ≤ lim.space := by
    have hs : LightLocalKeyRow.space (LightGlobalKeys.scratch (afterCover free h) h)
        (512*h) (outputCount (512*h) h) ≤ lim.space :=
      (le_max_left _ _).trans hkspace
    unfold LightLocalKeyRow.space LightGlobalKeys.scratch at hs
    omega
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.cover.meets (d := d+1) hw (by omega) hcspace hcword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.cover.meets (d := d+1) hw (by omega) hcspace hcword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro next μ₁ ⟨hnext,hheader,hdata,hrows,hindices,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have h0 : μ₁ free=(outputCount (512*h) h : ℤ) := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hheader 0 (by simp [LightLocalCoverInit.values,
      LightLocalParameters.values,LightLocalCounts.values,LightLocalCoverMetadata.values])
  have h6 : μ₁ (free+6)=(localPrime h : ℤ) := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hheader 6 (by simp [LightLocalCoverInit.values,
      LightLocalParameters.values,LightLocalCounts.values,LightLocalCoverMetadata.values])
  have h8 : μ₁ (free+8)=(512*h : ℤ) := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hheader 8 (by simp [LightLocalCoverInit.values,
      LightLocalParameters.values,LightLocalCounts.values,LightLocalCoverMetadata.values])
  have h9 : μ₁ (free+9)=(2*h : ℤ) := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hheader 9 (by simp [LightLocalCoverInit.values,
      LightLocalParameters.values,LightLocalCounts.values,LightLocalCoverMetadata.values])
  have h10 : μ₁ (free+10)=(scheduleSize h : ℤ) := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hheader 10 (by simp [LightLocalCoverInit.values,
      LightLocalParameters.values,LightLocalCounts.values,LightLocalCoverMetadata.values])
  have h12 : μ₁ (free+12)=(scheduleMaps (LightLocalCoverInit.base free) h : ℤ) := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hheader 12 (by simp [LightLocalCoverInit.values,
      LightLocalParameters.values,LightLocalCounts.values,LightLocalCoverMetadata.values])
  have hk := S.keys.meets_with_masks (d := d+1) (h := h) (J := J)
    (maps := scheduleMaps (LightLocalCoverInit.base free) h) (free := afterCover free h)
    hw (by omega) hkspace hkword le_rfl
    (fun j hj i hi => (hrows j hj i hi).1) (fun j hj i hi => (hrows j hj i hi).2)
  have haddress (i : ℕ) : ((free : ℤ)+(i : ℤ)).toNat=free+i := by omega
  have h6Read : μ₁ (((free : ℤ)+6).toNat)=(localPrime h : ℤ) := by
    rw [show ((free : ℤ)+6).toNat=free+6 by omega]
    exact h6
  have h8Read : μ₁ (((free : ℤ)+8).toNat)=(512*h : ℤ) := by
    rw [show ((free : ℤ)+8).toNat=free+8 by omega]
    exact h8
  have h9Read : μ₁ (((free : ℤ)+9).toNat)=(2*h : ℤ) := by
    rw [show ((free : ℤ)+9).toNat=free+9 by omega]
    exact h9
  have h10Read : μ₁ (((free : ℤ)+10).toNat)=(scheduleSize h : ℤ) := by
    rw [show ((free : ℤ)+10).toNat=free+10 by omega]
    exact h10
  have h12Read : μ₁ (((free : ℤ)+12).toNat)=(scheduleMaps (LightLocalCoverInit.base free) h : ℤ) := by
    rw [show ((free : ℤ)+12).toNat=free+12 by omega]
    exact h12
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hk _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hk ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h6Read, h8Read, h9Read, h10Read, h12Read, hnext, afterCover, ]; first | omega | (ring_nf; omega)) | omega | (simp [h0, h6Read, h8Read, h9Read, h10Read, h12Read, hnext, afterCover] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, h0, h6Read, h8Read, h9Read, h10Read, h12Read, hnext, afterCover] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hr,hcount,hkeys,hmasks,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hr,hcount,hkeys,LightLocalCoverRetention.header_of_kept hheader hkeep₂,
    LightLocalCoverRetention.data_of_kept hdata hkeep₂,
    LightLocalCoverRetention.rows_of_kept hrows hkeep₂,
    LightLocalCoverRetention.indices_of_kept hindices hkeep₂,hmasks,?_⟩
  intro a ha
  exact (hkeep₂ a (by omega)).trans (hkeep₁ a ha)

/-- Preserve the original host contract while exposing a stronger reusable API above. -/
theorem Procs.meets {pMain h J free : ℕ} {μ : ℕ → ℤ} (S : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+J+11 ≤ lim.depth)
    (hspace : space free h J ≤ lim.space) (hword : (word h J : ℤ) ≤ lim.word) :
    Meets lim P pMain d [h,J,free] μ (time h J)
      (fun r ν => r=(keyHeader free h J : ℤ) ∧
        ν (keyHeader free h J)=((LightGlobalKeys.localCount h^J : ℕ) : ℤ) ∧
        Seg ν (keyHeader free h J+1) (globalKeys h J) ∧
        Seg ν free (LightLocalCoverInit.values free h) ∧
        Data ν h (maps (LightLocalCoverInit.base free) h)
          (hist0 (LightLocalCoverInit.base free) h) (hist1 (LightLocalCoverInit.base free) h)
          (matrixPtr (LightLocalCoverInit.base free) h) ∧
        ScheduleRows ν h (scheduleMaps (LightLocalCoverInit.base free) h) ∧
        (∀ s : Occurrence h, ν (candidates (LightLocalCoverInit.base free) h+s.val)=
          (candidateAt h s : ℤ)) ∧ Kept μ ν free) := by
  exact (S.meets_with_masks hw hd hspace hword).mono le_rfl
    (fun _ _ ⟨hr,hc,hkeys,hheader,hdata,hrows,hindices,_,hkeep⟩ =>
      ⟨hr,hc,hkeys,hheader,hdata,hrows,hindices,hkeep⟩)

/-- Preserve the original initializer's procedure indices, then append
the key constructor and this two-call host. -/
def program : Program := LightLocalCoverInit.program++
  [LightGlobalKeys.body 54 57 64,LightSubsetEnumerationSetup.body 55 56,powTableBody,
    LightSubsetEnumeration.body 56,LightLocalKeys.body 58 63,LightLocalKeyRow.body 59 60 62,
    fillBody,LightMaskHashes.body 55 61,LightOneHot.body 61,LightArray.linearBody,copyBody,
    LightRadixKeys.body 64 65,LightRadixRows.body 66,LightReportingAffine.body,body 52 53]

def keyProcs : LightGlobalKeys.Procs program 53 :=
  ⟨54,55,56,57,64,65,66,rfl,rfl,rfl,rfl,
    ⟨58,63,rfl,⟨59,60,55,61,62,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩

def coverSetupProcs : LightLocalCoverSetup.Procs program 0 :=
  ⟨1,2,3,rfl,rfl,⟨31,8,32,33,34,35,4,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨5,24,29,⟨6,⟨7,12,19,⟨8,9,10,11,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,8,14,15,16,17,18,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨20,11,21,22,23,18,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,
      ⟨18,25,28,rfl,⟨26,21,27,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,⟨30,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def coverProcs : LightLocalCoverInit.Procs program 52 :=
  ⟨36,51,0,⟨37,45,50,⟨38,39,40,41,42,43,44,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨46,47,rfl,⟨48,⟨49,rfl,rfl⟩,rfl⟩,rfl⟩,rfl,rfl⟩,
    ⟨1,2,rfl,rfl,rfl⟩,coverSetupProcs,rfl⟩

def programProcs : Procs program 67 := ⟨52,53,coverProcs,keyProcs,rfl⟩

theorem program_length : program.length=68 := rfl

end ThreeSum.LightCoverKeys
end

section
/-! unit: Submission.ThreeSum.LightCoverKeyData (from Submission/Submission/ThreeSum/LightCoverKeyData.lean) -/

/-!
# The retained cover, output layers, and exact global key array

This bundle is produced by the actual cover/key host and remains valid when
later phases use its computed next free address. In particular the output
index decoder can read the original layer masks without reconstructing them.
-/

namespace ThreeSum.LightCoverKeyData

open Light GlobalEncoding GlobalKeyEnumeration LocalCoverBounds
open LightLocalCoverTables LightLocalCoverLayout LightLocalCoverSchedule

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def keyEnd (free h J : ℕ) : ℕ :=
  LightCoverKeys.keyHeader free h J+1+LightGlobalKeys.localCount h^J

theorem global_length (h J : ℕ) : (globalKeys h J).length=LightGlobalKeys.localCount h^J := by
  simp only [globalKeys_length,LightGlobalKeys.localCount,mul_pow]

theorem layer_end_le_header (free h J : ℕ) :
    LightCoverKeys.afterCover free h+outputCount (512*h) h ≤ LightCoverKeys.keyHeader free h J := by
  unfold LightCoverKeys.keyHeader LightGlobalKeys.scratch
  omega

theorem afterCover_le_keyEnd (free h J : ℕ) : LightCoverKeys.afterCover free h ≤ keyEnd free h J := by
  have hh := layer_end_le_header free h J
  unfold keyEnd
  omega

theorem free_le_keyEnd (free h J : ℕ) : free ≤ keyEnd free h J := by
  have hh := LightLocalCoverRetention.base_le_nextFree (LightLocalCoverInit.base free) h
  have hk := afterCover_le_keyEnd free h J
  change free+20 ≤ LightCoverKeys.afterCover free h at hh
  omega

theorem keyEnd_le_space (free h J : ℕ) : keyEnd free h J ≤ LightCoverKeys.space free h J := by
  have hg : LightRadixKeys.space (LightGlobalKeys.scratch (LightCoverKeys.afterCover free h) h)
      (LightGlobalKeys.localCount h) J ≤ LightGlobalKeys.space (LightCoverKeys.afterCover free h) h J :=
    le_max_right _ _
  exact hg.trans (le_max_right _ _)

structure Stored (μ : ℕ → ℤ) (free h J : ℕ) : Prop where
  count : μ (LightCoverKeys.keyHeader free h J)=((LightGlobalKeys.localCount h^J : ℕ) : ℤ)
  keys : Seg μ (LightCoverKeys.keyHeader free h J+1) (globalKeys h J)
  header : Seg μ free (LightLocalCoverInit.values free h)
  data : Data μ h (maps (LightLocalCoverInit.base free) h)
    (hist0 (LightLocalCoverInit.base free) h) (hist1 (LightLocalCoverInit.base free) h)
    (matrixPtr (LightLocalCoverInit.base free) h)
  rows : ScheduleRows μ h (scheduleMaps (LightLocalCoverInit.base free) h)
  indices : ∀ s : Occurrence h, μ (candidates (LightLocalCoverInit.base free) h+s.val)=
    (candidateAt h s : ℤ)
  masks : ∀ i < outputCount (512*h) h, μ (LightCoverKeys.afterCover free h+i)=
    (LocalMaskGraph.maskAt (512*h) (2*h) i : ℤ)

theorem Stored.of_kept {μ ν : ℕ → ℤ} {free h J : ℕ} (H : Stored μ free h J)
    (K : Kept μ ν (keyEnd free h J)) : Stored ν free h J := by
  have hafter := afterCover_le_keyEnd free h J
  have hafterK : Kept μ ν (LightCoverKeys.afterCover free h) := fun i hi => K i (by omega)
  refine ⟨?_,?_,LightLocalCoverRetention.header_of_kept H.header hafterK,
    LightLocalCoverRetention.data_of_kept H.data hafterK,
    LightLocalCoverRetention.rows_of_kept H.rows hafterK,
    LightLocalCoverRetention.indices_of_kept H.indices hafterK,?_⟩
  · rw [K _ (by unfold keyEnd; omega)]
    exact H.count
  · apply H.keys.congr
    intro i hi
    rw [global_length] at hi
    exact K _ (by unfold keyEnd; omega)
  · intro i hi
    have hh := layer_end_le_header free h J
    rw [K _ (by unfold keyEnd; omega)]
    exact H.masks i hi

theorem program_meets {lim : Limits} {μ : ℕ → ℤ} {h J free d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+J+11 ≤ lim.depth)
    (hspace : LightCoverKeys.space free h J ≤ lim.space)
    (hword : (LightCoverKeys.word h J : ℤ) ≤ lim.word) :
    Meets lim LightCoverKeys.program 67 d [h,J,free] μ (LightCoverKeys.time h J)
      (fun r ν => r=(LightCoverKeys.keyHeader free h J : ℤ) ∧ Stored ν free h J ∧ Kept μ ν free) := by
  exact (LightCoverKeys.programProcs.meets_with_masks hw hd hspace hword).mono le_rfl
    (fun _ _ ⟨hr,hc,hk,hh,hd,hs,hi,hm,hkeep⟩ => ⟨hr,⟨hc,hk,hh,hd,hs,hi,hm⟩,hkeep⟩)

end ThreeSum.LightCoverKeyData
end


