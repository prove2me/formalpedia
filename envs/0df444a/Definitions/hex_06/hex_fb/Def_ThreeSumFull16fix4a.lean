-- Prove2me | Definitions.hex_06.hex_fb.Def_ThreeSumFull16fix4a
-- name    : ThreeSumFull16fix4a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:51:31.825309+00:00
-- url     : https://prove2.me/theorems/06fb9117-532a-5de7-8bf4-05b5625c13e1
-- title:
--   ThreeSumFull16fix4a
-- statement:
--   ThreeSumFull16fix4a is the next chunk in the ThreeSum development, following the published chunk 15fix4. It is the first split piece (units 0-9) of the subcubic three-sum development, importing the published 15fix4 predecessor plus Mathlib.

import Definitions.hex_0d.hex_bd.Def_ThreeSumFull15fix4
import Mathlib
import Mathlib.Data.Nat.Choose.Vandermonde

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightParameterInit (from Submission/Submission/ThreeSum/LightParameterInit.lean) -/

/-!
# One fixed integer-parameter initializer from the input length

The program starts with only `n`, an output pointer, and a scratch pointer.
It constructs the exact block schedule, local graph counts, selected local
prime, cap, typed global output count, radix, rounded band size, and prime
window. Every helper in the fixed program has an operational contract.
-/

namespace ThreeSum.LightParameterInit

open Light LocalCoverBounds Scales

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def half (n : ℕ) : ℕ := microHalf (inputBits n)

def values (n : ℕ) : List ℤ :=
  ((LightScales.values n ++ LightLocalParameters.values (half n)) ++
    LightGlobalSizes.values (LightGlobalSizes.localCount n) (localRadix n)
      (blockCount (inputBits n)) (mu n)) ++ [(primeWindow n : ℤ)]

def body (pCore pLocal pGlobal pSqrt pPower : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCore [v 0,v 1] 3 ) (Stmt.seq (
  .set 4 (M ((Expr.op Op.add (v 1 ) ( k 1)))) ) (Stmt.seq (
  .call pLocal [v 4,(Expr.op Op.add (v 1 ) ( k 5)),v 2] 5 ) (Stmt.seq (
  .set 6 (M ((Expr.op Op.add (v 1 ) ( k 3)))) ) (Stmt.seq (
  .set 7 (M ((Expr.op Op.add (v 1 ) ( k 5)))) ) (Stmt.seq (
  .call pGlobal [v 7,v 5,v 6,v 3,(Expr.op Op.add (v 1 ) ( k 13))] 8 ) (Stmt.seq (
  .set 9 (M (v 1)) ) (Stmt.seq (
  .call pSqrt [v 9] 10 ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (v 10 ) ( k 1))) ) (Stmt.seq (
  .call pPower [k 2,v 11] 12 ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 18))) (v 12) ) (
  .set 0 (v 8)
))))))))))))

def time (n : ℕ) : ℕ := LightScales.time n+LightLocalParameters.time (half n)+
  LightGlobalSizes.time (LightGlobalSizes.localCount n) (blockCount (inputBits n)) (mu n)+
  sqrtTime (inputBits n)+LightNatPower.time (windowExponent (inputBits n))+400

def space (work n : ℕ) : ℕ := LightLocalParameters.space work (half n)

def word (n : ℕ) : ℕ := 1000*(n+1)+LightLocalParameters.word (half n)+
  LightGlobalSizes.word (LightGlobalSizes.localCount n) (localRadix n)
    (blockCount (inputBits n)) (mu n)+100*(primeWindow n+inputBits n+1)

structure Procs (P : Program) (pMain : ℕ) where
  pCore : ℕ
  pLocal : ℕ
  pGlobal : ℕ
  pSqrt : ℕ
  pPower : ℕ
  core : LightScales.Procs P pCore
  localParams : LightLocalParameters.Procs P pLocal
  globalSizes : LightGlobalSizes.Procs P pGlobal
  sqrt : P[pSqrt]? = some sqrtBody
  power : P[pPower]? = some LightNatPower.body
  main : P[pMain]? = some (body pCore pLocal pGlobal pSqrt pPower)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {n dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*half n+6 ≤ lim.depth)
    (hout : dst+19 ≤ work) (hspace : space work n ≤ lim.space)
    (hword : (word n : ℤ) ≤ lim.word) :
    Meets lim P pMain d [n,dst,work] μ (time n)
      (fun r μ' => r = (radix n : ℤ) ∧ Seg μ' dst (values n) ∧
        KeptBut μ μ' work dst 19) := by
  have hCoreWord : ((1000*(n+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 1000*(n+1) ≤ word n := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hLocalWord : (LightLocalParameters.word (half n) : ℤ) ≤ lim.word := by
    have hh : LightLocalParameters.word (half n) ≤ word n := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hGlobalWord : (LightGlobalSizes.word (LightGlobalSizes.localCount n) (localRadix n)
      (blockCount (inputBits n)) (mu n) : ℤ) ≤ lim.word := by
    have hh : LightGlobalSizes.word (LightGlobalSizes.localCount n) (localRadix n)
      (blockCount (inputBits n)) (mu n) ≤ word n := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hAuxWord : ((100*(primeWindow n+inputBits n+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 100*(primeWindow n+inputBits n+1) ≤ word n := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwork : work ≤ lim.space := by
    have hh : LightLocalCounts.space work (half n) ≤ lim.space :=
      (le_max_left _ _).trans hspace
    unfold LightLocalCounts.space at hh
    omega
  have hbits := LightScales.inputBits_le_self n
  have hhalf : half n ≤ n := (LightScales.microHalf_le_self (inputBits n)).trans hbits
  have hmu : mu n ≤ n := (LightScales.totalSize_le_self (inputBits n)).trans hbits
  have hJ : blockCount (inputBits n) ≤ 20*n :=
    (LightScales.blockCount_le _).trans (Nat.mul_le_mul_left _ hbits)
  have hglobalBound (x : ℕ) (hx : x ≤ LightGlobalSizes.word (LightGlobalSizes.localCount n)
      (localRadix n) (blockCount (inputBits n)) (mu n)) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hGlobalWord
  have hCWord := hglobalBound (LightGlobalSizes.localCount n) (by unfold LightGlobalSizes.word; omega)
  have hpWord := hglobalBound (localRadix n) (by unfold LightGlobalSizes.word; omega)
  have hRWord : (radix n : ℤ) ≤ lim.word :=
    hglobalBound (radix n) (by unfold LightGlobalSizes.word radix; omega)
  have hWindowWord : (primeWindow n : ℤ) ≤ lim.word := by omega
  have hsqrt := Nat.sqrt_le_self (inputBits n)
  have he : windowExponent (inputBits n) ≤ inputBits n+1 := by unfold windowExponent; omega
  have heWord : (windowExponent (inputBits n) : ℤ) ≤ lim.word := by omega
  have hWindowPowers (i : ℕ) (hi : i ≤ windowExponent (inputBits n)) :
      ((2^i : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hi)).trans hWindowWord
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.core.meets (d := d+1) (μ := μ) (n := n) (dst := dst) hw (by omega) hCoreWord (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.core.meets (d := d+1) (μ := μ) (n := n) (dst := dst) hw (by omega) hCoreWord (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time] <;> omega)
      on_goal -1 => (rintro total μ₁ ⟨htotal,hcore,hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hhalfRead : μ₁ (dst+1) = (half n : ℤ) := by
    simpa [LightScales.values,half] using hcore 1 (by simp [LightScales.values])
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (half n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhalfRead, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhalfRead, LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhalfRead, LightNatPower.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.localParams.meets (d := d+1) (μ := μ₁) (h := half n) (dst := dst+5) (work := work) hw (by omega) (by omega) hspace hLocalWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.localParams.meets (d := d+1) (μ := μ₁) (h := half n) (dst := dst+5) (work := work) hw (by omega) (by omega) hspace hLocalWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time] <;> omega)
      on_goal -1 => (rintro pval μ₂ ⟨hpval,hlocal,hkept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpval' : pval = (localRadix n : ℤ) := hpval
  have hcore₂ : Seg μ₂ dst (LightScales.values n) := by
    apply hcore.congr
    intro i hi
    have hi' : i < 5 := by simpa [LightScales.values] using hi
    exact hkept₂ _ ⟨by omega,Or.inl (by omega)⟩
  have hprefix₂ : Seg μ₂ dst (LightScales.values n ++ LightLocalParameters.values (half n)) := by
    apply seg_append.mpr
    exact ⟨hcore₂,by simpa [LightScales.values] using hlocal⟩
  have hJread : μ₂ (dst+3) = (blockCount (inputBits n) : ℤ) := by
    simpa [LightScales.values] using hcore₂ 3 (by simp [LightScales.values])
  have hCread : μ₂ (dst+5) = (LightGlobalSizes.localCount n : ℤ) := by
    simpa [LightLocalParameters.values,LightLocalCounts.values,half,LightGlobalSizes.localCount]
      using hlocal 0 (by simp [LightLocalParameters.values,LightLocalCounts.values])
  have hJnat : ((dst : ℤ)+3).toNat = dst+3 := by
    rw [show (dst : ℤ)+3 = ((dst+3 : ℕ) : ℤ) by omega,Int.toNat_natCast]
  have hCnat : ((dst : ℤ)+5).toNat = dst+5 := by
    rw [show (dst : ℤ)+5 = ((dst+5 : ℕ) : ℤ) by omega,Int.toNat_natCast]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (blockCount (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hJnat, hJread, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hJnat, hJread, LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hJnat, hJread, LightNatPower.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightGlobalSizes.localCount n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hCnat, hCread, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hCnat, hCread, LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hCnat, hCread, LightNatPower.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.globalSizes.meets (d := d+1) (μ := μ₂) (C := LightGlobalSizes.localCount n) (p := localRadix n) (J := blockCount (inputBits n)) (mu := mu n) (dst := dst+13) hw (by omega) (LightGlobalSizes.localCount_pos n) (localPrime_pos (half n)) (by omega) hGlobalWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.globalSizes.meets (d := d+1) (μ := μ₂) (C := LightGlobalSizes.localCount n) (p := localRadix n) (J := blockCount (inputBits n)) (mu := mu n) (dst := dst+13) hw (by omega) (LightGlobalSizes.localCount_pos n) (localPrime_pos (half n)) (by omega) hGlobalWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval', htotal, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpval', htotal, LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpval', htotal, LightNatPower.time] <;> omega)
      on_goal -1 => (rintro rglobal μ₃ ⟨hglobalResult,hglobal,hkept₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have hglobalResult' : rglobal = (radix n : ℤ) := hglobalResult
  have hprefix₃ : Seg μ₃ dst
      (LightScales.values n ++ LightLocalParameters.values (half n)) := by
    apply hprefix₂.congr
    intro i hi
    have hi' : i < 13 := by
      simpa [LightScales.values,LightLocalParameters.values,LightLocalCounts.values] using hi
    exact hkept₃ _ (Or.inl (by omega))
  have hfull : Seg μ₃ dst
      ((LightScales.values n ++ LightLocalParameters.values (half n)) ++
        LightGlobalSizes.values (LightGlobalSizes.localCount n) (localRadix n)
          (blockCount (inputBits n)) (mu n)) := by
    apply seg_append.mpr
    exact ⟨hprefix₃,by simpa [LightScales.values,LightLocalParameters.values,LightLocalCounts.values] using hglobal⟩
  have hbitsRead : μ₃ dst = (inputBits n : ℤ) := by
    simpa [LightScales.values] using hprefix₃ 0 (by simp [LightScales.values])
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (inputBits n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbitsRead, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbitsRead, LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbitsRead, LightNatPower.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((sqrt_meets (d := d+1) (K := inputBits n) S.sqrt μ₃ (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (sqrt_meets (d := d+1) (K := inputBits n) S.sqrt μ₃ (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time] <;> omega)
      on_goal -1 => (rintro rt μ₄ ⟨hrt,hmem₄⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₄
  have hrt' : rt+1 = (windowExponent (inputBits n) : ℤ) := by
    simpa [windowExponent] using congrArg (fun z : ℤ => z+1) hrt
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (windowExponent (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrt', LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrt', LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrt', LightNatPower.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightNatPower.meets (d := d+1) (b := 2) (e := windowExponent (inputBits n)) S.power μ₃ heWord hWindowPowers) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightNatPower.meets (d := d+1) (b := 2) (e := windowExponent (inputBits n)) S.power μ₃ heWord hWindowPowers) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time] <;> omega)
      on_goal -1 => (rintro window μ₅ ⟨hwindow,hmem₅⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₅
  have hwindow' : window = (primeWindow n : ℤ) := hwindow
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+18) (primeWindow n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hwindow', LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hwindow', LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hwindow', LightNatPower.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (radix n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hglobalResult', LightNatPower.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hglobalResult', LightNatPower.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hglobalResult', LightNatPower.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · simpa [values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values] using hfull.snoc (primeWindow n : ℤ)
  · intro a ha
    change Function.update μ₃ (dst+18) _ a = μ a
    rw [Function.update_of_ne (by omega)]
    exact (hkept₃ a (by omega)).trans
      ((hkept₂ a ⟨ha.1,by omega⟩).trans (hkept₁ a (by omega)))

def program : Program :=
  [body 1 6 20 16 21,
    LightScales.body 2 3 4 5,log2Body,cbrtCeilBody,halfBody,LightSmallDivide.body,
    LightLocalParameters.body 7 15 5,LightLocalCounts.body 8,LightSubsetSetup.body 9 13 14,
    LightPascal.buildBody 10 11,fillBody,LightPascal.rowBody 12,LightArray.linearBody,
    powTableBody,LightSubsetAddress.rankBody 14,
    LightSelectedPrime.body 16 17,sqrtBody,LightPrimePool.body 18,LightPrimality.body 19,emodBody,
    LightGlobalSizes.body 21 5 16,LightNatPower.body]

def procs : Procs program 0 :=
  ⟨1,6,20,16,21,
    ⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨7,15,5,⟨8,9,10,11,12,13,14,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
      ⟨16,17,rfl,⟨18,⟨19,rfl,rfl⟩,rfl⟩,rfl⟩,rfl,rfl⟩,
    ⟨21,5,16,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {n dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*half n+6 ≤ lim.depth)
    (hout : dst+19 ≤ work) (hspace : space work n ≤ lim.space)
    (hword : (word n : ℤ) ≤ lim.word) :
    Meets lim program 0 d [n,dst,work] μ (time n)
      (fun r μ' => r = (radix n : ℤ) ∧ Seg μ' dst (values n) ∧
        KeptBut μ μ' work dst 19) := procs.meets hw hd hout hspace hword

end ThreeSum.LightParameterInit
end

section
/-! unit: Submission.ThreeSum.EncodedColorParameterData (from Submission/Submission/ThreeSum/EncodedColorParameterData.lean) -/

/-! # Physical control reads for one selected-color workspace -/

namespace ThreeSum.EncodedColorParameterData

open Light Scales BandScales

theorem reads {μ : ℕ → ℤ} {params n : ℕ} (H : Seg μ params (LightParameterInit.values n)) :
    μ params=(inputBits n : ℤ) ∧ μ (params+1)=(microHalf (inputBits n) : ℤ) ∧
    μ (params+3)=(blockCount (inputBits n) : ℤ) ∧ μ (params+4)=(mu n : ℤ) ∧
    μ (params+14)=(radix n : ℤ) ∧ μ (params+17)=(bandSize n : ℤ) ∧
    μ (params+18)=(primeWindow n : ℤ) := by
  have h (i : ℕ) (hi : i < 19) := H.getD (i := i)
    (by simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,
      LightLocalCounts.values,LightGlobalSizes.values] using hi) 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [LightParameterInit.values,LightScales.values] using h 0 (by omega)
  · simpa [LightParameterInit.values,LightScales.values] using h 1 (by omega)
  · simpa [LightParameterInit.values,LightScales.values] using h 3 (by omega)
  · simpa [LightParameterInit.values,LightScales.values] using h 4 (by omega)
  · simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values_scales] using h 14 (by omega)
  · simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values_scales] using h 17 (by omega)
  · simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values_scales] using h 18 (by omega)

theorem color_reads {μ : ℕ → ℤ} {row W : ℕ} {color : Coloring.Parameter W}
    (H : Seg μ row (ColorParameters.fields color)) :
    μ row=(color.1.1.val : ℤ) ∧ μ (row+1)=(color.1.2.val : ℤ) ∧
    μ (row+2)=((color.2 (false,false)).val : ℤ) ∧ μ (row+3)=((color.2 (false,true)).val : ℤ) ∧
    μ (row+4)=((color.2 (true,false)).val : ℤ) ∧ μ (row+5)=((color.2 (true,true)).val : ℤ) := by
  have h (i : ℕ) (hi : i < 6) := H.getD (i := i) (by simpa [ColorParameters.fields] using hi) 0
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [ColorParameters.fields] using h 0 (by omega)
  · simpa [ColorParameters.fields] using h 1 (by omega)
  · simpa [ColorParameters.fields] using h 2 (by omega)
  · simpa [ColorParameters.fields] using h 3 (by omega)
  · simpa [ColorParameters.fields] using h 4 (by omega)
  · simpa [ColorParameters.fields] using h 5 (by omega)

end ThreeSum.EncodedColorParameterData
end

section
/-! unit: Submission.ThreeSum.LightEncodedColorPrimeCore (from Submission/Submission/ThreeSum/LightEncodedColorPrimeCore.lean) -/

/-!
# Actual common-prime construction with its reusable metadata retained

The verified depth, prime-pool and common-chain programs each run once.
Six header cells retain their controls before the pool and prefix arrays;
all temporary scoring memory follows the exact returned next-free pointer.
-/

namespace ThreeSum.LightEncodedColorPrimeCore

open Light BandCandidateRows EncodedColorPrimeData

set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

def body (pDepth pPool pChain : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDepth [v 9,v 10] 12 ) (Stmt.seq (
  .set 13 ((Expr.op Op.add (v 11 ) ( k 6))) ) (Stmt.seq (
  .call pPool [v 10,v 13] 14 ) (Stmt.seq (
  .set 15 ((Expr.op Op.add (v 13 ) ( (Expr.op Op.mul (k 3 ) ( v 10))))) ) (Stmt.seq (
  .call pChain [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 13,v 14,v 12,v 15] 16 ) (Stmt.seq (
  .set 17 ((Expr.op Op.add (Expr.op Op.add (v 15 ) ( v 12 )) ( k 1))) ) (Stmt.seq (
  .store (v 11) (v 16) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 11 ) ( k 1))) (v 12) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 11 ) ( k 2))) (v 17) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 11 ) ( k 3))) (v 13) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 11 ) ( k 4))) (v 14) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 11 ) ( k 5))) (v 15) ) (
  .set 0 (v 16)
)))))))))))))

def poolProgram : Program := ReportingHostRelocation.program LightBandPrimeDepth.program LightPrimePool.program
def joinedProgram : Program := ReportingHostRelocation.program poolProgram LightBandPrimeChain.program
def program : Program := joinedProgram ++ [body 0 1 22]

theorem program_length : program.length=24 := rfl

def time (maxMod g count M y U : ℕ) : ℕ :=
  LightBandPrimeDepth.time M y+LightPrimePool.time y+
    LightBandPrimeChain.time maxMod g count (LightPrimePool.size y) U (LightBandPrimeDepth.depth M y)+1000

def space (free maxMod g M y U : ℕ) : ℕ :=
  max (LightPrimePool.space (poolBase free) y)
    (LightBandPrimeChain.space (prefixBase free y) maxMod g U (LightBandPrimeDepth.depth M y))

def word (maxMod nA nB nC g count M y U : ℕ) : ℕ :=
  max (LightBandPrimeDepth.word M y)
    (max (LightPrimePool.word y)
      (LightBandWeightedScore.word maxMod nA nB nC g count (LightPrimePool.size y) U))

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g recs M y free maxMod U : ℕ}

theorem program_meets (rs : List Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hy : 0 < y) (hg : 0 < g)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrecs : recs+4*rs.length ≤ free)
    (hspace : space free maxMod g M y U ≤ lim.space)
    (hword : (word maxMod nA nB nC g rs.length M y U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+9 ≤ lim.depth)
    (hrecords : Seg μ recs (cells rs))
    (hflag : ∀ r ∈ rs, r.flag=0 ∨ r.flag=1)
    (hvalid : ∀ r ∈ rs, r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hmax : (4*y)^(LightBandPrimeDepth.depth M y+1) ≤ maxMod) :
    Meets lim program 23 d [a,b,c,nA,nB,nC,g,recs,rs.length,M,y,free] μ
      (time maxMod g rs.length M y U)
      (fun result ν =>
        result=(LightBandPrimeConstruction.modulus y nA nB nC g
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs (LightBandPrimeDepth.depth M y) : ℤ) ∧
        EncodedColorPrimeData.Stored ν free M y
          (LightBandPrimeConstruction.modulus y nA nB nC g
            (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs) ∧
        Kept μ ν free) := by
  let qs := LightBandPrimeConstruction.modulus y nA nB nC g
    (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs
  have hdWord : (LightBandPrimeDepth.word M y : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hpWord : (LightPrimePool.word y : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))).trans hword
  have hcWord : (LightBandWeightedScore.word maxMod nA nB nC g rs.length (LightPrimePool.size y) U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans hword
  have hpSpace : LightPrimePool.space (poolBase free) y ≤ lim.space := (le_max_left _ _).trans hspace
  have hcSpace : LightBandPrimeChain.space (prefixBase free y) maxMod g U (LightBandPrimeDepth.depth M y) ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hpoolEnd : free+6+3*y ≤ lim.space := by unfold LightPrimePool.space poolBase at hpSpace; omega
  have hnext : nextFree free M y ≤ lim.space := by
    have hh := (le_max_right _ _).trans hcSpace
    change prefixBase free y+LightBandPrimeDepth.depth M y+1+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    exact (Nat.le_add_right _ _).trans hh
  have hnext' : free+6+3*y+LightBandPrimeDepth.depth M y+1 ≤ lim.space := hnext
  have hnextAddress : prefixBase free y+LightBandPrimeDepth.depth M y+1 ≤ lim.space := hnext
  have hsize := LightPrimePool.size_le y
  have hmaxWord : (maxMod : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (LightBandPrimeMinimum.maxMod_le_word maxMod nA nB nC g rs.length (LightPrimePool.size y) U)).trans hcWord
  have hqBound := (LightBandPrimeConstruction.modulus_bounds (nA := nA) (nB := nB) (nC := nC) (g := g)
    (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) rs (LightBandPrimeDepth.depth M y) hy).2
  have hqMax : qs (LightBandPrimeDepth.depth M y) ≤ maxMod := hqBound.trans
    ((Nat.pow_le_pow_right (by omega : 1 ≤ 4*y) (Nat.le_succ _)).trans hmax)
  have hqWord : (qs (LightBandPrimeDepth.depth M y) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hqMax).trans hmaxWord
  apply Meets.of_body (p := 23) (by rfl : program[23]?=some (body 0 1 22))
  unfold body time
  have hDepth := (((LightBandPrimeDepth.program_meets (d := d+1) (μ := μ) hy hdWord).append
    (LightPrimePool.program.map (ReportingHostRelocation.relocate 1))).append
    (LightBandPrimeChain.program.map (ReportingHostRelocation.relocate 4))).append [body 0 1 22]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hDepth _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hDepth ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro levels μ₀ ⟨hlevels,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₀
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (poolBase free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, poolBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [poolBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, poolBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hPool := ((ReportingHostRelocation.meets
    (LightPrimePool.program_meets (d := d+1) (μ := μ) (y := y) (free := poolBase free)
      hw (by omega) hy hpSpace hpWord) LightBandPrimeDepth.program).append
      (LightBandPrimeChain.program.map (ReportingHostRelocation.relocate 4))).append [body 0 1 22]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hPool _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hPool ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcount,hpool,keepPool⟩; try with_unfolding_none refine Ends.skip ?_))
  subst count
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (prefixBase free y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prefixBase, poolBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [prefixBase, poolBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, prefixBase, poolBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have records₁ : Seg μ₁ recs (cells rs) := by
    apply hrecords.congr
    intro i hi
    rw [cells_length] at hi
    exact keepPool _ (by unfold poolBase; omega)
  have valuesA₁ : ∀ i < nA, |μ₁ (a+i)| ≤ (U : ℤ) := by
    intro i hi; rw [keepPool _ (by unfold poolBase; omega)]; exact hA i hi
  have valuesB₁ : ∀ i < nB, |μ₁ (b+i)| ≤ (U : ℤ) := by
    intro i hi; rw [keepPool _ (by unfold poolBase; omega)]; exact hB i hi
  have valuesC₁ : ∀ i < nC, |μ₁ (c+i)| ≤ (U : ℤ) := by
    intro i hi; rw [keepPool _ (by unfold poolBase; omega)]; exact hC i hi
  have hChain := (ReportingHostRelocation.meets
    (LightBandPrimeChain.program_meets (d := d+1) (μ := μ₁) (aux := poolBase free) (free := prefixBase free y)
      (Y := 4*y) (LightPrimePool.prime y) rs hw (LightPrimePool.size_pos hy) hg
      (by unfold prefixBase poolBase; omega) (by unfold prefixBase poolBase; omega)
      (by unfold prefixBase poolBase; omega) (by unfold prefixBase poolBase; omega)
      (by unfold prefixBase; omega) hcSpace hcWord (by omega)
      records₁ hflag hvalid valuesA₁ valuesB₁ valuesC₁
      (fun i hi => hpool.read hi) (fun i hi => (LightPrimePool.prime_spec hi).1)
      (fun i hi j hj heq => LightPrimePool.prime_injective hi hj heq)
      (fun i hi => (LightPrimePool.prime_spec hi).2.2) hmax) poolProgram).append [body 0 1 22]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hChain _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hChain ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlevels, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlevels] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlevels] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hresult,hprefix,keepChain⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmod (i : ℕ) : BandPrimeChoice.modulus (LightPrimePool.prime y) (LightPrimePool.size y)
      nA nB nC g (fun j => μ₁ (a+j)) (fun j => μ₁ (b+j)) (fun j => μ₁ (c+j)) rs i=qs i :=
    BandPrimeChoice.modulus_congr rs (fun j hj => keepPool _ (by unfold poolBase; omega))
      (fun j hj => keepPool _ (by unfold poolBase; omega)) (fun j hj => keepPool _ (by unfold poolBase; omega)) i
  have hresult' : result=(qs (LightBandPrimeDepth.depth M y) : ℤ) := by rw [hresult,hmod]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (nextFree free M y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nextFree, hlevels, ]; first | omega | (ring_nf; omega)) | omega | (simp [nextFree, hlevels] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, nextFree, hlevels] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen free (qs (LightBandPrimeDepth.depth M y) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult', ]; first | omega | (ring_nf; omega)) | omega | (simp [hresult'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hresult'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+1) (LightBandPrimeDepth.depth M y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlevels, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlevels] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlevels] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+2) (nextFree free M y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+3) (poolBase free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, poolBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [poolBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, poolBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+4) (LightPrimePool.size y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+5) (prefixBase free y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prefixBase, poolBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [prefixBase, poolBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, prefixBase, poolBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (qs (LightBandPrimeDepth.depth M y) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult', ]; first | omega | (ring_nf; omega)) | omega | (simp [hresult'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hresult'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    have hi' : i < 6 := by simpa only [values,List.length_cons,List.length_nil] using hi
    interval_cases i <;> simp [values,qs]
  · dsimp only
    apply hpool.congr
    intro i hi
    have hi' : i < LightPrimePool.size y := by simpa only [LightPrimePool.size,List.length_map] using hi
    repeat' rw [Function.update_of_ne (by unfold poolBase; omega)]
    exact keepChain _ (by unfold prefixBase; omega)
  · intro i hi
    dsimp only
    repeat' rw [Function.update_of_ne (by unfold prefixBase poolBase; omega)]
    exact (hprefix i hi).trans (congrArg Int.ofNat (hmod i))
  · intro i hi
    dsimp only
    repeat' rw [Function.update_of_ne (by omega)]
    exact (keepChain i (by unfold prefixBase poolBase; omega)).trans (keepPool i (by unfold poolBase; omega))

end ThreeSum.LightEncodedColorPrimeCore
end

section
/-! unit: Submission.ThreeSum.LightSourceBandHistSelect (from Submission/Submission/ThreeSum/LightSourceBandHistSelect.lean) -/

/-! # Actual constant-time retained histogram selection with empty padding -/

namespace ThreeSum.LightSourceBandHistSelect

open Light BandPartition SourceBandPairData SourceBandPairSlices

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def finishBody : Stmt := (Stmt.seq ( .store (v 2) (v 3) ) ( .store ((Expr.op Op.add (v 2 ) ( k 1))) (v 4)
))

def rightBody : Stmt :=
  (Stmt.seq (
  .ite ((Cond.lt (v 1 ) ( M ((Expr.op Op.add (v 0 ) ( k 3))))))
    (.set 4 (M ((Expr.op Op.add (Expr.op Op.add (M ((Expr.op Op.add (v 0 ) ( k 2))) ) ( (Expr.op Op.mul (k 6 ) ( v 1)) )) ( k 3))))) .skip ) (
  finishBody
))

/-- The pair-catalog header, common band index, and two temporary cells. -/
def body : Stmt :=
  (Stmt.seq (
  .set 3 (M ((Expr.op Op.add (v 0 ) ( k 4)))) ) (Stmt.seq (
  .set 4 (M ((Expr.op Op.add (v 0 ) ( k 4)))) ) (Stmt.seq (
  .ite ((Cond.lt (v 1 ) ( M ((Expr.op Op.add (v 0 ) ( k 1))))))
    (.set 3 (M ((Expr.op Op.add (Expr.op Op.add (M (v 0) ) ( (Expr.op Op.mul (k 6 ) ( v 1)) )) ( k 3))))) .skip ) (
  rightBody
))))

variable {lim : Limits} {P : Program} {d : ℕ}

theorem finish_ends {μ : ℕ → ℤ} {pair i dst left right : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hs : dst+2 ≤ lim.space)
    (hl : left ≤ lim.space) (hr : right ≤ lim.space) :
    Ends lim P d finishBody ⟨frame [pair,i,dst,left,right],μ⟩ 40
      (fun σ => σ.mem dst=(left : ℤ) ∧ σ.mem (dst+1)=(right : ℤ) ∧ Kept μ σ.mem dst) := by
  unfold finishBody
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (left : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (right : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Function.update_of_ne (by omega),Function.update_self]
  · exact Function.update_self _ _ _
  · intro a ha
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

theorem right_ends {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p m i dst left : ℕ} {shift : ℤ}
    (H : Stored μ fL fR pair NL NR g p m shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hm : 0 < m)
    (hb : next pair NL NR g m ≤ dst) (hs : dst+2 ≤ lim.space)
    (hwN : ((NL+NR+i+6 : ℕ) : ℤ) ≤ lim.word) (hl : left ≤ lim.space) :
    Ends lim P d rightBody
      ⟨frame [pair,i,dst,left,zeroBase pair NL NR g m],μ⟩ 200
      (fun σ => σ.mem dst=(left : ℤ) ∧
        σ.mem (dst+1)=(histRight pair NL NR g m i : ℤ) ∧ Kept μ σ.mem dst) := by
  obtain ⟨hbaseL,hcountL,hbaseR,hcountR,hzero,_⟩ := heads_read H
  have ho := ordered pair NL NR g m
  have hcounts := size_le NR g
  have hcountWord : (size NR g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show size NR g ≤ NL+NR+i+6 by omega)).trans hwN
  have hindexWord : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : i ≤ NL+NR+i+6)).trans hwN
  have h6 : (6 : ℤ) ≤ lim.word := by omega
  have hheadBound : pair+8 ≤ dst := by unfold leftBase at ho; omega
  have hzeroBound : zeroBase pair NL NR g m ≤ lim.space := by omega
  have htarget := right_end pair NL NR g m i
  have haddr2 : ((pair : ℤ)+2).toNat=pair+2 := by omega
  have haddr3 : ((pair : ℤ)+3).toNat=pair+3 := by omega
  unfold rightBody
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((i : ℤ) < (size NR g : ℤ)) (fun hy => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountR, haddr3, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountR, haddr3] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountR, haddr3] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hi : i < size NR g := by omega
    have hhead := SourceBandLayout.header_end (base := rightBase pair NL g m) (m := m) hi
    have hend := SourceBandLayout.flat_end_le_work (base := rightBase pair NL g m) (m := m) hi
    change SourceBandLayout.flat (rightBase pair NL g m) NR g m i+SourceBandLayout.cap NR g ≤
      zeroBase pair NL NR g m at hend
    unfold SourceBandLayout.flat SourceBandLayout.cursor SourceBandLayout.offsets SourceBandLayout.codes at hend
    have haddr : ((rightBase pair NL g m : ℤ)+6*(i : ℤ)+3).toNat=rightBase pair NL g m+6*i+3 := by omega
    have haddrWord : (rightBase pair NL g m : ℤ)+6*(i : ℤ)+3 < lim.space := by exact_mod_cast (by omega : rightBase pair NL g m+6*i+3 < lim.space)
    have hprod : (6 : ℤ)*(i : ℤ) ≤ lim.word := by omega
    have hread := (H.right i hi).headHist
    have he : histRight pair NL NR g m i=SourceBandLayout.hist (rightBase pair NL g m) NR g m i := by
      simp only [histRight,histogramPtr,if_pos hi]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (SourceBandLayout.hist (rightBase pair NL g m) NR g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbaseR, haddr2, haddr, hread, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbaseR, haddr2, haddr, hread] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbaseR, haddr2, haddr, hread] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    rw [he]
    (focus (refine Ends.pieceLast (finish_ends hw hs hl (by omega)) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hi : ¬ i < size NR g := by omega
    have he : histRight pair NL NR g m i=zeroBase pair NL NR g m := by
      simp only [histRight,histogramPtr,if_neg hi]
    rw [he]
    (focus (refine Ends.pieceLast (finish_ends hw hs hl hzeroBound) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

theorem meets {pMain : ℕ} (hmain : P[pMain]?=some body)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p m i dst : ℕ} {shift : ℤ}
    (H : Stored μ fL fR pair NL NR g p m shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hm : 0 < m)
    (hb : next pair NL NR g m ≤ dst) (hs : dst+2 ≤ lim.space)
    (hwN : ((NL+NR+i+6 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pMain d [pair,i,dst] μ 400
      (fun _ ν => ν dst=(histLeft pair NL NR g m i : ℤ) ∧
        ν (dst+1)=(histRight pair NL NR g m i : ℤ) ∧ Kept μ ν dst) := by
  obtain ⟨hbaseL,hcountL,hbaseR,hcountR,hzero,_⟩ := heads_read H
  have ho := ordered pair NL NR g m
  have hcounts := size_le NL g
  have hcountWord : (size NL g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show size NL g ≤ NL+NR+i+6 by omega)).trans hwN
  have hindexWord : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : i ≤ NL+NR+i+6)).trans hwN
  have h6 : (6 : ℤ) ≤ lim.word := by omega
  have hheadBound : pair+8 ≤ dst := by unfold leftBase at ho; omega
  have hzeroBound : zeroBase pair NL NR g m ≤ lim.space := by omega
  have htarget := left_end pair NL NR g m i
  have haddr1 : ((pair : ℤ)+1).toNat=pair+1 := by omega
  have haddr4 : ((pair : ℤ)+4).toNat=pair+4 := by omega
  apply Meets.of_body hmain
  unfold body
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (zeroBase pair NL NR g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hzero, haddr4, ]; first | omega | (ring_nf; omega)) | omega | (simp [hzero, haddr4] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hzero, haddr4] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (zeroBase pair NL NR g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hzero, haddr4, ]; first | omega | (ring_nf; omega)) | omega | (simp [hzero, haddr4] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hzero, haddr4] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((i : ℤ) < (size NL g : ℤ)) (fun hy => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountL, haddr1, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountL, haddr1] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountL, haddr1] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hi : i < size NL g := by omega
    have hhead := SourceBandLayout.header_end (base := leftBase pair) (m := m) hi
    have hend := SourceBandLayout.flat_end_le_work (base := leftBase pair) (m := m) hi
    change SourceBandLayout.flat (leftBase pair) NL g m i+SourceBandLayout.cap NL g ≤
      rightBase pair NL g m at hend
    unfold SourceBandLayout.flat SourceBandLayout.cursor SourceBandLayout.offsets SourceBandLayout.codes at hend
    have haddr : ((leftBase pair : ℤ)+6*(i : ℤ)+3).toNat=leftBase pair+6*i+3 := by omega
    have haddrWord : (leftBase pair : ℤ)+6*(i : ℤ)+3 < lim.space := by exact_mod_cast (by omega : leftBase pair+6*i+3 < lim.space)
    have hprod : (6 : ℤ)*(i : ℤ) ≤ lim.word := by omega
    have hread := (H.left i hi).headHist
    have he : histLeft pair NL NR g m i=SourceBandLayout.hist (leftBase pair) NL g m i := by
      simp only [histLeft,histogramPtr,if_pos hi]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (SourceBandLayout.hist (leftBase pair) NL g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbaseL, haddr, hread, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbaseL, haddr, hread] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbaseL, haddr, hread] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    rw [he]
    (focus (refine Ends.pieceLast (right_ends H hw hm hb hs hwN (by omega)) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hi : ¬ i < size NL g := by omega
    have he : histLeft pair NL NR g m i=zeroBase pair NL NR g m := by
      simp only [histLeft,histogramPtr,if_neg hi]
    rw [he]
    (focus (refine Ends.pieceLast (right_ends H hw hm hb hs hwN hzeroBound) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

def program : Program := [body]

end ThreeSum.LightSourceBandHistSelect
end

section
/-! unit: Submission.ThreeSum.LightSourceBandBankStep (from Submission/Submission/ThreeSum/LightSourceBandBankStep.lean) -/

/-! # Construct every occurrence bank for one common original-band index -/

namespace ThreeSum.LightSourceBandBankStep

open Light GlobalEncoding BlockEncoding BlockCoefficientRows BlockSourceEncoding
open LocalCoverBounds SubsetAddress LightBlockSourceBatchLayout BlockSourceOccurrenceOrder

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

/-- The twelve retained-source controls and cover pointers, pair catalog,
output bank base, compact capacity, occurrence count, and common band index. -/
def body (pSelect pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSelect [v 12,v 16,v 13] 17 ) (Stmt.seq (
  .set 18 ((Expr.op Op.mul (v 0 ) ( v 1))) ) (Stmt.seq (
  .set 19 ((Expr.op Op.add (Expr.op Op.add (Expr.op Op.add ((Expr.op Op.mul (k 5 ) ( v 14)) ) ( (Expr.op Op.mul (k 2 ) ( v 18)) )) ( k 2 )) ( (Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( ((Expr.op Op.add (v 18 ) ( k 1))) )) ( v 14))))) ) (Stmt.seq (
  .set 20 ((Expr.op Op.add (v 13 ) ( (Expr.op Op.mul (k 2 ) ( v 15))))) ) (Stmt.seq (
  .set 21 ((Expr.op Op.add (v 20 ) ( (Expr.op Op.mul (v 15 ) ( v 19))))) ) (Stmt.seq (
  .set 22 ((Expr.op Op.add (v 21 ) ( v 14))) ) (Stmt.seq (
  .set 23 ((Expr.op Op.add (v 22 ) ( v 18))) ) (Stmt.seq (
  .set 24 ((Expr.op Op.add (v 23 ) ( k 2))) ) (
  .call pBatch [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    M (v 13),M ((Expr.op Op.add (v 13 ) ( k 1))),v 13,v 14,v 15,v 20,v 19,v 21,v 22,v 23,v 24] 25
)))))))))

def time (h J cut : ℕ) : ℕ := LightBlockSourceBatch.time (LightBlockSourceCatalog.count h J) h J cut+1500

def word (NL NR h J : ℕ) : ℕ := LightBlockSourceRetainedHost.word NL NR h J+2*NL+2*NR+32

structure Procs (P : Program) (pMain : ℕ) where
  pSelect : ℕ
  pBatch : ℕ
  select : P[pSelect]?=some LightSourceBandHistSelect.body
  batch : LightBlockSourceBatch.Procs P pBatch
  main : P[pMain]?=some (body pSelect pBatch)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p h J cut occ maps candidates histL histR base i : ℕ}
    {shift : ℤ} (H : SourceBandPairData.Stored μ fL fR pair NL NR g p (modulus h J) shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+12 ≤ lim.depth)
    (hg : 0 < g) (hi : i < SourceBandPairSlices.count NL NR g) (hcut : cut ≤ J*(512*h))
    (hpair : SourceBandPairData.next pair NL NR g (modulus h J) ≤ base)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ base)
    (hcandidates : candidates+scheduleSize h ≤ base)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hspace : LightBlockSourceRetainedHost.space
      (work base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut) h J ≤ lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hoccRead : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
      μ (occ+k*J+j)=(occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,histL,histR,
        pair,base,downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,i]
      μ (time h J cut) (fun _ ν =>
        LightBlockSourceCatalog.Stored ν h J base cut (p : ℤ) shift
          (SourceBandPartition.source NL g i) (fun t : Fin NL => fL t.val)
          (SourceBandPartition.source NR g i) (fun t : Fin NR => fR t.val) ∧ Kept μ ν base) := by
  have hm := modulus_pos h J
  have hc : 0 < LightBlockSourceCatalog.count h J := pow_pos (OutputDecodeRecords.schedule_pos h) J
  have hs : work base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut+(J*(512*h)+1) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hwork : work base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut ≤ lim.space := by omega
  have hbanks := banks_le_work base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut
  have hbanksAddr : (base : ℤ)+2*(LightBlockSourceCatalog.count h J : ℤ) ≤ lim.word :=
    (by exact_mod_cast hbanks.trans hwork :
      (base : ℤ)+2*(LightBlockSourceCatalog.count h J : ℤ) ≤ lim.space).trans hw
  have hbase2 : base+2 ≤ lim.space := by unfold banks at hbanks; omega
  have hNL := BandPartition.size_le NL g
  have hNR := BandPartition.size_le NR g
  have hiN : i ≤ NL+NR := by unfold SourceBandPairSlices.count at hi; omega
  have hselWord : ((NL+NR+i+6 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have hsWord : (LightBlockSourceRetainedHost.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have h32 : (32 : ℤ) ≤ lim.word := by unfold word at hword; omega
  have hwidth : (J : ℤ)*(512*(h : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show J*(512*h) ≤ lim.space by omega) :
      (J : ℤ)*(512*(h : ℤ)) ≤ lim.space).trans hw
  have hwidthNonneg : (0 : ℤ) ≤ (J : ℤ)*(512*(h : ℤ)) := by positivity
  have hwidthPlus : (J*(512*h) : ℤ)+1 ≤ lim.word := by
    exact (by exact_mod_cast (show J*(512*h)+1 ≤ lim.space by omega) :
      (J*(512*h) : ℤ)+1 ≤ lim.space).trans hw
  have hstrideN : stride (J*(512*h)) cut ≤ lim.space := by
    have hp := Nat.le_mul_of_pos_left (stride (J*(512*h)) cut) hc
    rw [BlockSourceCatalogCosts.work_address] at hwork
    nlinarith
  have hstrideExpr : 5*downsetCap (J*(512*h)) cut+2*(J*(512*h))+2+
      2*(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ lim.space := by
    simpa only [stride,family,Nat.mul_assoc] using hstrideN
  have hstrideZ : (5 : ℤ)*(downsetCap (J*(512*h)) cut : ℤ)+2*(J*(512*h) : ℤ)+2+
      2*((J*(512*h) : ℤ)+1)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hstrideExpr :
      (5 : ℤ)*(downsetCap (J*(512*h)) cut : ℤ)+2*(J*(512*h) : ℤ)+2+
        2*((J*(512*h) : ℤ)+1)*(downsetCap (J*(512*h)) cut : ℤ) ≤ lim.space).trans hw
  have hcapNonneg : (0 : ℤ) ≤ (downsetCap (J*(512*h)) cut : ℤ) := Int.natCast_nonneg _
  have hfamNonneg : (0 : ℤ) ≤ 2*((J*(512*h) : ℤ)+1)*(downsetCap (J*(512*h)) cut : ℤ) := by positivity
  have hfamilyNonneg : (0 : ℤ) ≤ ((J*(512*h) : ℤ)+1)*(downsetCap (J*(512*h)) cut : ℤ) := by positivity
  have hstrideAssoc : (5 : ℤ)*(downsetCap (J*(512*h)) cut : ℤ)+2*(J*(512*h) : ℤ)+2+
      2*(((J*(512*h) : ℤ)+1)*(downsetCap (J*(512*h)) cut : ℤ)) ≤ lim.word := by
    simpa only [mul_assoc] using hstrideZ
  have hmask := masks_le_work base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut
  have hmaskAddr : (banks base (LightBlockSourceCatalog.count h J) : ℤ)+
      (LightBlockSourceCatalog.count h J : ℤ)*(stride (J*(512*h)) cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hmask.trans hwork :
      (banks base (LightBlockSourceCatalog.count h J) : ℤ)+
        (LightBlockSourceCatalog.count h J : ℤ)*(stride (J*(512*h)) cut : ℤ) ≤ lim.space).trans hw
  have hmaskProdNonneg : (0 : ℤ) ≤
      (LightBlockSourceCatalog.count h J : ℤ)*(stride (J*(512*h)) cut : ℤ) := by positivity
  have hbits : maskBase base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut+
      downsetCap (J*(512*h)) cut ≤ lim.space := by unfold work rowOut bitBase at hwork; omega
  have hrow : bitBase base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut+J*(512*h) ≤ lim.space := by
    unfold work rowOut at hwork
    omega
  have hrowZ : (bitBase base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut : ℤ)+
      (J*(512*h) : ℤ) ≤ lim.word := (by exact_mod_cast hrow :
        (bitBase base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut : ℤ)+(J*(512*h) : ℤ) ≤ lim.space).trans hw
  have hworkN : rowOut base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut+2 ≤ lim.space := hwork
  have hsrcL := (SourceBandPairSlices.left_end pair NL NR g (modulus h J) i).trans hpair
  have hsrcR := (SourceBandPairSlices.right_end pair NL NR g (modulus h J) i).trans hpair
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSourceBandHistSelect.meets (d := d+1) C.select H hw hm hpair hbase2 hselWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSourceBandHistSelect.meets (d := d+1) C.select H hw hm hpair hbase2 hselWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro unused ν ⟨headL,headR,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (J*(512*h) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stride (J*(512*h)) cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stride, family, mul_assoc, ]; first | omega | (ring_nf; omega)) | omega | (simp [stride, family, mul_assoc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, stride, family, mul_assoc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (banks base (LightBlockSourceCatalog.count h J) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, banks, ]; first | omega | (ring_nf; omega)) | omega | (simp [banks] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, banks] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (maskBase base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, maskBase, slot, ]; first | omega | (ring_nf; omega)) | omega | (simp [maskBase, slot] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, maskBase, slot] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bitBase base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bitBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [bitBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, bitBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rowOut base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowOut, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowOut] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rowOut] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work base (LightBlockSourceCatalog.count h J) (J*(512*h)) cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, work, ]; first | omega | (ring_nf; omega)) | omega | (simp [work] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, work] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have H' := H.of_kept hm kept hpair
  have hcover' := hcover.of_kept kept hmaps hcandidates hleft hright
  have hrows : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
      ν (occ+k*J+j)=(occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ) := by
    intro k hk j hj
    have hp := Nat.mul_le_mul_right J (show k+1 ≤ LightBlockSourceCatalog.count h J by omega)
    exact (kept _ (by nlinarith)).trans (hoccRead k hk j hj)
  have hlenL := (SourceBandLayout.len_le_cap NL g i).trans (min_le_left _ _)
  have hlenR := (SourceBandLayout.len_le_cap NR g i).trans (min_le_left _ _)
  have hword' := (Int.ofNat_le.mpr (SourceBandBankLayout.word_mono (h := h) (J := J) hlenL hlenR)).trans hsWord
  have hrun := C.batch.meets (d := d+1) (μ := ν) (cut := cut) (p := p) (shift := shift)
    (occ := occ) (maps := maps) (candidates := candidates) (histL := histL) (histR := histR)
    (sourceHistL := SourceBandPairSlices.histLeft pair NL NR g (modulus h J) i)
    (sourceHistR := SourceBandPairSlices.histRight pair NL NR g (modulus h J) i)
    (base := base) (count := LightBlockSourceCatalog.count h J)
    (SourceBandPartition.source NL g i) (fun t : Fin NL => fL t.val)
    (SourceBandPartition.source NR g i) (fun t : Fin NR => fR t.val) (representative h J)
    (fun j => fL (BandPartition.start g i+j)) (fun j => fR (BandPartition.start g i+j))
    (SourceBandPartition.equiv NL g i) (SourceBandPartition.equiv NR g i)
    hw (by omega) hcut hocc hmaps hcandidates hleft hright hsrcL hsrcR hspace hword'
    (fun _ => rfl) (fun _ => rfl)
    (SourceBandPairSlices.left_histogram H'.toData hg)
    (SourceBandPairSlices.right_histogram H'.toData hg) hrows hcover'
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, headL, headR, ]; first | omega | (ring_nf; omega)) | omega | (simp [headL, headR] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, headL, headR] <;> omega)
      on_goal -1 => (rintro result ν' ⟨stored,kept'⟩; try with_unfolding_none refine Ends.skip ?_))
  exact ⟨stored,fun a ha => (kept' a ha).trans (kept a ha)⟩

end ThreeSum.LightSourceBandBankStep
end

section
/-! unit: Submission.ThreeSum.LightSourceBandBankBatch (from Submission/Submission/ThreeSum/LightSourceBandBankBatch.lean) -/

/-! # Actual source-bank catalog loop over common padded band indices -/

namespace ThreeSum.LightSourceBandBankBatch

open Light GlobalEncoding BlockEncoding BlockCoefficientRows BlockSourceEncoding
open LocalCoverBounds SubsetAddress BlockSourceOccurrenceOrder SourceBandBankLayout

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def body (pStep : ℕ) : Stmt :=
  .for 18 (v 16) (
    .call pStep [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
      (Expr.op Op.add (
      v 13 ) ( (Expr.op Op.mul (v 18 ) ( v 17)))),v 14,v 15,v 18] 19)

def time (NL NR g h J cut : ℕ) : ℕ :=
  SourceBandPairSlices.count NL NR g*(LightSourceBandBankStep.time h J cut+200)+20

structure Procs (P : Program) (pMain : ℕ) where
  pStep : ℕ
  step : LightSourceBandBankStep.Procs P pStep
  main : P[pMain]?=some (body pStep)

def Inv (μ : ℕ → ℤ) (fL fR : ℕ → ℤ)
    (pair NL NR g p h J cut occ maps candidates histL histR base : ℕ) (shift : ℤ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,
      histL,histR,pair,base,downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,
      SourceBandPairSlices.count NL NR g,span h J cut,i,r],ν⟩ ∧
    (∀ j < i, At ν fL fR base NL NR g h J cut (p : ℤ) shift j) ∧ Kept μ ν base

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p h J cut occ maps candidates histL histR base : ℕ}
    {shift : ℤ} (H : SourceBandPairData.Stored μ fL fR pair NL NR g p (modulus h J) shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+13 ≤ lim.depth)
    (hg : 0 < g) (hcut : cut ≤ J*(512*h))
    (hpair : SourceBandPairData.next pair NL NR g (modulus h J) ≤ base)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ base)
    (hcandidates : candidates+scheduleSize h ≤ base)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hspace : baseAt base h J cut (SourceBandPairSlices.count NL NR g) ≤ lim.space)
    (hword : (LightSourceBandBankStep.word NL NR h J : ℤ) ≤ lim.word)
    (hoccRead : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
      μ (occ+k*J+j)=(occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,histL,histR,
        pair,base,downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,
        SourceBandPairSlices.count NL NR g,span h J cut]
      μ (time NL NR g h J cut) (fun _ ν =>
        (∀ i < SourceBandPairSlices.count NL NR g,
          At ν fL fR base NL NR g h J cut (p : ℤ) shift i) ∧ Kept μ ν base) := by
  have hm := modulus_pos h J
  have hbase : base ≤ lim.space := by unfold baseAt at hspace; omega
  have hNL := BandPartition.size_le NL g
  have hNR := BandPartition.size_le NR g
  have hcount : SourceBandPairSlices.count NL NR g ≤ NL+NR := by unfold SourceBandPairSlices.count; omega
  have hcountWord : (SourceBandPairSlices.count NL NR g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show SourceBandPairSlices.count NL NR g ≤ LightSourceBandBankStep.word NL NR h J by
      unfold LightSourceBandBankStep.word; omega)).trans hword
  apply Meets.of_body C.main
  unfold body time
  refine Ends.for (Inv μ fL fR pair NL NR g p h J cut occ maps candidates histL histR base shift)
    (SourceBandPairSlices.count NL NR g) (LightSourceBandBankStep.time h J cut+192)
    ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro i hi
      omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hiEnd := (baseAt_mono base h J cut (show i+1 ≤ SourceBandPairSlices.count NL NR g by omega)).trans hspace
    have hiSpace : LightBlockSourceRetainedHost.space
        (LightBlockSourceBatchLayout.work (baseAt base h J cut i) (LightBlockSourceCatalog.count h J) (J*(512*h)) cut)
        h J ≤ lim.space := by rw [complete_end]; exact hiEnd
    have hiBase : base ≤ baseAt base h J cut i := Nat.le_add_right _ _
    have hnewBase : baseAt base h J cut i ≤ lim.space :=
      (baseAt_mono base h J cut (show i ≤ i+1 by omega)).trans hiEnd
    have hprod : (i : ℤ)*(span h J cut : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show i*span h J cut ≤ lim.space by unfold baseAt at hnewBase; omega) :
        (i : ℤ)*(span h J cut : ℤ) ≤ lim.space).trans hw
    have hprodNonneg : (0 : ℤ) ≤ (i : ℤ)*(span h J cut : ℤ) := by positivity
    have hbaseExpr : (base : ℤ)+(i : ℤ)*(span h J cut : ℤ) ≤ lim.word :=
      (by exact_mod_cast hnewBase : (base : ℤ)+(i : ℤ)*(span h J cut : ℤ) ≤ lim.space).trans hw
    have H' := H.of_kept hm kept hpair
    have hcover' := hcover.of_kept kept hmaps hcandidates hleft hright
    have hrows : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
        ν (occ+k*J+j)=(occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ) := by
      intro k hk j hj
      have hp := Nat.mul_le_mul_right J (show k+1 ≤ LightBlockSourceCatalog.count h J by omega)
      exact (kept _ (by nlinarith)).trans (hoccRead k hk j hj)
    have hrun := C.step.meets (d := d+1) (μ := ν) (base := baseAt base h J cut i)
      H' hw (by omega) hg hi hcut (hpair.trans hiBase) (hocc.trans hiBase)
      (hmaps.trans hiBase) (hcandidates.trans hiBase) (hleft.trans hiBase) (hright.trans hiBase)
      hiSpace hword hrows hcover'
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, baseAt, ]; first | omega | (ring_nf; omega)) | omega | (simp [baseAt] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, baseAt] <;> omega)
      on_goal -1 => (rintro s ν' ⟨stored,kept'⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,s,ν',by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (written j hj).of_kept kept' (baseAt_mono base h J cut (by omega))
      · exact stored
    · intro a ha
      exact (kept' a (by omega)).trans (kept a ha)
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    simp

end ThreeSum.LightSourceBandBankBatch
end

section
/-! unit: Submission.ThreeSum.LightSourceBandBanks (from Submission/Submission/ThreeSum/LightSourceBandBanks.lean) -/

/-!
# One occurrence catalog reused across all original source bands

The physical B/C band counts determine the loop length. A single radix
decoder loop constructs the occurrence rows. The bank loop then selects
retained histograms and builds exactly two families per common band and
occurrence. The result header stores the first bank base, band count, band
stride, next free address, and occurrence-row pointer.
-/

namespace ThreeSum.LightSourceBandBanks

open Light GlobalEncoding BlockEncoding BlockCoefficientRows BlockSourceEncoding
open LocalCoverBounds SubsetAddress BlockSourceOccurrenceOrder SourceBandBankLayout SourceBandBankData

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def afterCountBody (pRows pBanks : ℕ) : Stmt :=
  (Stmt.seq (
  .set 19 ((Expr.op Op.add (v 13 ) ( k 5))) ) (Stmt.seq (
  .set 20 ((Expr.op Op.add (v 19 ) ( (Expr.op Op.mul (v 18 ) ( v 17))))) ) (Stmt.seq (
  .call pRows [v 15,v 0,v 16,v 7,v 20] 21 ) (Stmt.seq (
  .store (v 13) (v 19) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 13 ) ( k 1))) (v 18) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 13 ) ( k 2))) (v 17) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 13 ) ( k 3))) (v 20) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 13 ) ( k 4))) (v 7) ) (Stmt.seq (
  .call pBanks [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 19,v 14,v 15,v 18,v 17] 21 ) (
  .set 0 (v 20)
))))))))))

def body (pRows pBanks : ℕ) : Stmt :=
  (Stmt.seq (
  .set 18 (M ((Expr.op Op.add (v 12 ) ( k 1)))) ) (Stmt.seq (
  .ite ((Cond.lt (v 18 ) ( M ((Expr.op Op.add (v 12 ) ( k 3)))))) (.set 18 (M ((Expr.op Op.add (v 12 ) ( k 3))))) .skip ) (
  afterCountBody pRows pBanks
)))

def afterTime (NL NR g h J cut : ℕ) : ℕ :=
  LightSourceOccurrenceArray.time (LightBlockSourceCatalog.count h J) J+
    LightSourceBandBankBatch.time NL NR g h J cut+1000

def time (NL NR g h J cut : ℕ) : ℕ :=
  LightSourceOccurrenceArray.time (LightBlockSourceCatalog.count h J) J+
    LightSourceBandBankBatch.time NL NR g h J cut+1200

def space (base NL NR g h J cut : ℕ) : ℕ :=
  max (LightOutputDecodeDigits.space (finish base NL NR g h J cut) (LightBlockSourceCatalog.count h J))
    (span h J cut)

def word (NL NR h J : ℕ) : ℕ :=
  max (LightSourceBandBankStep.word NL NR h J)
    (LightOutputDecodeDigits.word (LightBlockSourceCatalog.count h J) (scheduleSize h) J)

structure Procs (P : Program) (pMain : ℕ) where
  pRows : ℕ
  pDigits : ℕ
  pDivide : ℕ
  pBanks : ℕ
  rows : P[pRows]?=some (LightSourceOccurrenceArray.body pDigits)
  digits : P[pDigits]?=some (LightOutputDecodeDigits.body pDivide)
  divide : P[pDivide]?=some LightOutputDecodeDivide.body
  banks : LightSourceBandBankBatch.Procs P pBanks
  main : P[pMain]?=some (body pRows pBanks)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem afterCount_ends {pRows pDigits pDivide pBanks : ℕ}
    (hrows : P[pRows]?=some (LightSourceOccurrenceArray.body pDigits))
    (hdigits : P[pDigits]?=some (LightOutputDecodeDigits.body pDivide))
    (hdivide : P[pDivide]?=some LightOutputDecodeDivide.body)
    (C : LightSourceBandBankBatch.Procs P pBanks)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p h J cut occ maps candidates histL histR base K : ℕ}
    {shift : ℤ} (H : SourceBandPairData.Stored μ fL fR pair NL NR g p (modulus h J) shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+14 ≤ lim.depth)
    (hg : 0 < g) (hcut : cut ≤ J*(512*h)) (hK : K=SourceBandPairSlices.count NL NR g)
    (hpair : SourceBandPairData.next pair NL NR g (modulus h J) ≤ occ)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ occ)
    (hcandidates : candidates+scheduleSize h ≤ occ)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hspace : space base NL NR g h J cut ≤ lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Ends lim P d (afterCountBody pRows pBanks)
      ⟨frame [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,histL,histR,
        pair,base,downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,scheduleSize h,span h J cut,K],μ⟩
      (afterTime NL NR g h J cut) (fun σ =>
        σ.loc 0=(finish base NL NR g h J cut : ℤ) ∧
        Stored σ.mem fL fR base NL NR g h J cut occ (p : ℤ) shift ∧ Kept μ σ.mem occ) := by
  subst K
  have hm := modulus_pos h J
  have hsRows : LightOutputDecodeDigits.space (finish base NL NR g h J cut) (LightBlockSourceCatalog.count h J) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsSpan : span h J cut ≤ lim.space := (le_max_right _ _).trans hspace
  have hs : finish base NL NR g h J cut ≤ lim.space := by unfold LightOutputDecodeDigits.space at hsRows; omega
  have hfirst : first base ≤ finish base NL NR g h J cut := Nat.le_add_right _ _
  have hbase : base+5 ≤ lim.space := hfirst.trans hs
  have hwBanks : (LightSourceBandBankStep.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwRows : (LightOutputDecodeDigits.word (LightBlockSourceCatalog.count h J) (scheduleSize h) J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hNL := BandPartition.size_le NL g
  have hNR := BandPartition.size_le NR g
  have hcount : SourceBandPairSlices.count NL NR g ≤ NL+NR := by unfold SourceBandPairSlices.count; omega
  have hcountWord : (SourceBandPairSlices.count NL NR g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show SourceBandPairSlices.count NL NR g ≤ LightSourceBandBankStep.word NL NR h J by
      unfold LightSourceBandBankStep.word; omega)).trans hwBanks
  have h32 : (32 : ℤ) ≤ lim.word := by unfold LightSourceBandBankStep.word at hwBanks; omega
  have hendAddr : (first base : ℤ)+(SourceBandPairSlices.count NL NR g : ℤ)*(span h J cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hs : (first base : ℤ)+(SourceBandPairSlices.count NL NR g : ℤ)*(span h J cut : ℤ) ≤ lim.space).trans hw
  have hendNonneg : (0 : ℤ) ≤ (SourceBandPairSlices.count NL NR g : ℤ)*(span h J cut : ℤ) := by positivity
  unfold afterCountBody afterTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (first base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, first, ]; first | omega | (ring_nf; omega)) | omega | (simp [first] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, first] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finish, baseAt, ]; first | omega | (ring_nf; omega)) | omega | (simp [finish, baseAt] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, finish, baseAt] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hrunRows := LightSourceOccurrenceArray.meets (d := d+1) (μ := μ)
    (N := LightBlockSourceCatalog.count h J) (J := J) (m := scheduleSize h) (dst := occ)
    (work := finish base NL NR g h J cut) hrows hdigits hdivide hw (by omega)
    (OutputDecodeRecords.schedule_pos h) (by unfold first at hfirst; omega) hsRows hwRows
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunRows _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunRows ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨rows,keptRows⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen base (first base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+1) (SourceBandPairSlices.count NL NR g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+2) (span h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+3) (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+4) (occ : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  let ν₂ := Function.update (Function.update (Function.update (Function.update (Function.update ν₁ base
    (first base : ℤ)) (base+1) (SourceBandPairSlices.count NL NR g : ℤ)) (base+2) (span h J cut : ℤ))
    (base+3) (finish base NL NR g h J cut : ℤ)) (base+4) (occ : ℤ)
  have keptHeads : Kept ν₁ ν₂ base := by
    intro a ha
    dsimp only [ν₂]
    repeat' rw [Function.update_of_ne (by omega)]
  have headData : Seg ν₂ base (header base NL NR g h J cut occ) := by
    intro i hi
    have hi' : i < 5 := by simpa only [header,List.length_cons,List.length_nil] using hi
    interval_cases i <;> simp [ν₂,header]
  have H₁ := H.of_kept hm keptRows hpair
  have H₂ := H₁.of_kept hm keptHeads (by omega)
  have cover₁ := hcover.of_kept keptRows hmaps hcandidates hleft hright
  have cover₂ := cover₁.of_kept keptHeads (by omega) (by omega) (by omega) (by omega)
  have rows₂ : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
      ν₂ (occ+k*J+j)=((OutputDecodeOrder.indices (scheduleSize h) J k).getD j 0 : ℤ) := by
    intro k hk j hj
    have hp := Nat.mul_le_mul_right J (show k+1 ≤ LightBlockSourceCatalog.count h J by omega)
    exact (keptHeads _ (by nlinarith)).trans (rows k hk j hj)
  have occurrenceRows : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
      ν₂ (occ+k*J+j)=(occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ) := by
    intro k hk j hj
    rw [row_coordinate hj]
    exact rows₂ k hk j hj
  have hrunBanks := C.meets (d := d+1) (μ := ν₂) (base := first base)
    H₂ hw (by omega) hg hcut (by unfold first; omega) (by unfold first; omega)
    (by unfold first; omega) (by unfold first; omega) (by unfold first; omega) (by unfold first; omega)
    hs hwBanks occurrenceRows cover₂
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunBanks _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunBanks ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ν₃ ⟨banks,keptBanks⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,⟨?_,banks,?_⟩,?_⟩
  · intro i hi
    have hi' : i < 5 := by simpa only [header,List.length_cons,List.length_nil] using hi
    exact (keptBanks _ (by unfold first; omega)).trans (headData i hi)
  · intro k hk j hj
    have hp := Nat.mul_le_mul_right J (show k+1 ≤ LightBlockSourceCatalog.count h J by omega)
    exact (keptBanks _ (by unfold first; nlinarith)).trans (rows₂ k hk j hj)
  · intro a ha
    exact (keptBanks a (by unfold first; omega)).trans
      ((keptHeads a (by omega)).trans (keptRows a ha))

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p h J cut occ maps candidates histL histR base : ℕ}
    {shift : ℤ} (H : SourceBandPairData.Stored μ fL fR pair NL NR g p (modulus h J) shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+14 ≤ lim.depth)
    (hg : 0 < g) (hcut : cut ≤ J*(512*h))
    (hpair : SourceBandPairData.next pair NL NR g (modulus h J) ≤ occ)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ occ)
    (hcandidates : candidates+scheduleSize h ≤ occ)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hspace : space base NL NR g h J cut ≤ lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,histL,histR,
        pair,base,downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,scheduleSize h,span h J cut]
      μ (time NL NR g h J cut) (fun r ν =>
        r=(finish base NL NR g h J cut : ℤ) ∧
        Stored ν fL fR base NL NR g h J cut occ (p : ℤ) shift ∧ Kept μ ν occ) := by
  obtain ⟨_,hcountL,_,hcountR,_⟩ := SourceBandPairSlices.heads_read H
  have hsRows : LightOutputDecodeDigits.space (finish base NL NR g h J cut) (LightBlockSourceCatalog.count h J) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hs : finish base NL NR g h J cut ≤ lim.space := by unfold LightOutputDecodeDigits.space at hsRows; omega
  have hfirst : first base ≤ finish base NL NR g h J cut := Nat.le_add_right _ _
  have hbaseSpace : base+5 ≤ lim.space := hfirst.trans hs
  have ho := SourceBandPairData.ordered pair NL NR g (modulus h J)
  have hhead : pair+8 ≤ base := by unfold SourceBandPairData.leftBase at ho; omega
  have hwBanks : (LightSourceBandBankStep.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hNL := BandPartition.size_le NL g
  have hNR := BandPartition.size_le NR g
  have hcountWordL : (BandPartition.size NL g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show BandPartition.size NL g ≤ LightSourceBandBankStep.word NL NR h J by
      unfold LightSourceBandBankStep.word; omega)).trans hwBanks
  have hcountWordR : (BandPartition.size NR g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show BandPartition.size NR g ≤ LightSourceBandBankStep.word NL NR h J by
      unfold LightSourceBandBankStep.word; omega)).trans hwBanks
  have h32 : (32 : ℤ) ≤ lim.word := by unfold LightSourceBandBankStep.word at hwBanks; omega
  have haddr1 : ((pair : ℤ)+1).toNat=pair+1 := by omega
  have haddr3 : ((pair : ℤ)+3).toNat=pair+3 := by omega
  have htime : afterTime NL NR g h J cut=
      LightSourceOccurrenceArray.time (LightBlockSourceCatalog.count h J) J+
        LightSourceBandBankBatch.time NL NR g h J cut+1000 := rfl
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (BandPartition.size NL g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountL, haddr1, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountL, haddr1] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountL, haddr1] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((BandPartition.size NL g : ℤ) < (BandPartition.size NR g : ℤ)) (fun hy => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountR, haddr3, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountR, haddr3] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountR, haddr3] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hK : BandPartition.size NR g=SourceBandPairSlices.count NL NR g := by
      unfold SourceBandPairSlices.count
      omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (BandPartition.size NR g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountR, haddr3, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountR, haddr3] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountR, haddr3] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus (refine Ends.pieceLast (afterCount_ends C.rows C.digits C.divide C.banks H hw hd hg hcut hK hpair hocc hmaps hcandidates hleft hright hspace hword hcover) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hK : BandPartition.size NL g=SourceBandPairSlices.count NL NR g := by
      unfold SourceBandPairSlices.count
      omega
    (focus (refine Ends.pieceLast (afterCount_ends C.rows C.digits C.divide C.banks H hw hd hg hcut hK hpair hocc hmaps hcandidates hleft hright hspace hword hcover) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

end ThreeSum.LightSourceBandBanks
end

section
/-! unit: Submission.ThreeSum.LightSourceBandBanksProgram (from Submission/Submission/ThreeSum/LightSourceBandBanksProgram.lean) -/

/-! # Closed program for one shared occurrence table and all original source banks -/

namespace ThreeSum.LightSourceBandBanksProgram

open Light

def program : Program := LightBlockSourceBatchProgram.program ++
  [LightSourceBandHistSelect.body,LightSourceBandBankStep.body 43 42,
    LightSourceBandBankBatch.body 44,LightSourceOccurrenceArray.body 47,
    LightOutputDecodeDigits.body 48,LightOutputDecodeDivide.body,LightSourceBandBanks.body 46 45]

def sourceProcs : LightBlockSourceRetainedHost.Procs program 0 :=
  ⟨1,2,3,4,5,22,rfl,rfl,rfl,rfl,
    ⟨6,12,⟨7,8,9,10,11,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,⟨14,15,16,17,rfl,rfl,rfl,⟨18,19,20,21,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ⟨23,24,25,rfl,rfl,
      ⟨26,27,28,40,29,30,31,32,33,34,35,36,37,38,39,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩

def batchProcs : LightBlockSourceBatch.Procs program 42 :=
  ⟨41,⟨0,sourceProcs,rfl⟩,rfl⟩

def programProcs : LightSourceBandBanks.Procs program 49 :=
  ⟨46,47,48,45,rfl,rfl,rfl,⟨44,⟨43,42,rfl,batchProcs,rfl⟩,rfl⟩,rfl⟩

theorem program_length : program.length=50 := rfl

end ThreeSum.LightSourceBandBanksProgram
end


