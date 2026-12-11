-- Prove2me | Definitions.hex_f7.hex_70.Def_ThreeSumFull21fix4t5b
-- name    : ThreeSumFull21fix4t5b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:52:09.469245+00:00
-- url     : https://prove2.me/theorems/f770fd82-b070-5c13-bbf4-0f6c51c4e0a7
-- title:
--   ThreeSumFull21fix4t5b
-- statement:
--   ThreeSumFull21fix4t5b is the next chunk of the three-sum repair development, importing only the published Def_ThreeSumFull21fix4t5a module and Mathlib. It continues the repair chain toward the final three-sum target.

import Definitions.hex_34.hex_04.Def_ThreeSumFull21fix4t5a
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightEncodedColorPrimeHost (from Submission/Submission/ThreeSum/LightEncodedColorPrimeHost.lean) -/

/-! # Original selected color to its retained common prime and physical arrays -/

namespace ThreeSum.LightEncodedColorPrimeHost

open Light Scales BandScales ArithmeticStageBounds ColorClassLists EncodedColorLayout

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

variable {lim : Limits} {d : ℕ}

theorem program_meets_input {μ : ℕ → ℤ} {src n params row free U : ℕ}
    (color : Coloring.Parameter (inputBits n+1)) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : 0 < n) (hR : 4 ≤ radix n)
    (hsrc : src+n ≤ free) (hparams : params+19 ≤ free) (hrow : row+6 ≤ free)
    (hspace : inputSpace free n U ≤ lim.space) (hword : (inputWord n U : ℤ) ≤ lim.word)
    (hd : d+depth n ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ))
    (hparameters : Seg μ params (LightParameterInit.values n))
    (hcolor : Seg μ row (ColorParameters.fields color)) :
    Meets lim program 71 d [src,n,params,row,free] μ (inputTime n U)
      (fun r ν => r=(prime free n (bandSize n) : ℤ) ∧
        EncodedColorPrimeReadyData.Output ν free n color x ∧ Kept μ ν free) := by
  have hsNorm : LightEncodedColorNormalize.space free n ≤ lim.space := (le_max_left _ _).trans hspace
  have hsPrime : LightEncodedColorPrimeCore.space (prime free n (bandSize n)) (maxMod n) (bandSize n)
      (radix n) (primeWindow n) U ≤ lim.space := (le_max_right _ _).trans hspace
  have hwNorm : (LightEncodedColorNormalize.word n U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show _ ≤ inputWord n U by unfold inputWord; omega)).trans hword
  have hwPrime : (LightEncodedColorPrime.word (maxMod n) n n n (bandSize n) (radix n) (primeWindow n) U : ℤ) ≤
      lim.word := (Int.ofNat_le.mpr (show _ ≤ inputWord n U by unfold inputWord; omega)).trans hword
  have hsmall (z : ℕ) (hz : z ≤ inputWord n U) : (z : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hz).trans hword
  have hG := hsmall (bandSize n) (by unfold inputWord; omega)
  have hM := hsmall (radix n) (by unfold inputWord; omega)
  have hY := hsmall (primeWindow n) (by unfold inputWord; omega)
  have hdNorm : d+1+LightBandRawAColor.depth (inputBits n+1) n (bandSize n)+2 ≤ lim.depth := by
    unfold depth at hd; omega
  have hdPrime : d+1+Nat.clog 2 (maxMod n)+10 ≤ lim.depth := by unfold depth at hd; omega
  have hmeta : prime free n (bandSize n)+6 ≤ lim.space := by
    have hh := (le_max_left _ _).trans hsPrime
    unfold LightPrimePool.space EncodedColorPrimeData.poolBase at hh
    omega
  have hfree := free_le_prime free n (bandSize n)
  have hEnd : normalizedEnd free n (bandSize n)+1 ≤ lim.space := by
    change prime free n (bandSize n) ≤ lim.space
    omega
  obtain ⟨hav,hae,hbv,hbe,hcv,hce,htables,hrecords⟩ := normalized_ends free n (bandSize n)
  have add1 : ((free : ℤ)+1).toNat=free+1 := by omega
  have add2 : ((free : ℤ)+2).toNat=free+2 := by omega
  have add3 : ((free : ℤ)+3).toNat=free+3 := by omega
  have add4 : ((free : ℤ)+4).toNat=free+4 := by omega
  have add5 : ((free : ℤ)+5).toNat=free+5 := by omega
  have add6 : ((free : ℤ)+6).toNat=free+6 := by omega
  have par14 : ((params : ℤ)+14).toNat=params+14 := by omega
  have par17 : ((params : ℤ)+17).toNat=params+17 := by omega
  have par18 : ((params : ℤ)+18).toNat=params+18 := by omega
  apply Meets.of_body (p := 71) (by rfl : program[71]?=some (body 45 70))
  unfold body inputTime
  have hNorm := ((LightEncodedColorNormalize.program_meets (d := d+1) (μ := μ) (src := src) (params := params)
    (row := row) (free := free) color x hw hn hsrc hparams hrow hsNorm hwNorm hdNorm hread hbound hparameters hcolor).append
      (LightEncodedColorPrime.program.map (ReportingHostRelocation.relocate 46))).append [body 45 70]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hNorm _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hNorm ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro ptr μ₁ ⟨hptr,⟨heads,A,hsA,B,hsB,C,hsC,hcount,normalized⟩,keptNorm⟩; try with_unfolding_none refine Ends.skip ?_))
  have params₁ := hparameters.of_kept keptNorm (by
    simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values] using hparams)
  obtain ⟨_,_,_,_,readM,readG,readY⟩ := EncodedColorParameterData.reads params₁
  obtain ⟨readA,readAE,readB,readBE,readC,readCE,readRec,_⟩ := EncodedColorNormalizedData.heads_read heads
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (prime free n (bandSize n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hptr, prime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hptr, prime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hptr, prime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (av free n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readA, ]; first | omega | (ring_nf; omega)) | omega | (simp [readA] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readA] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ae free n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readAE, add1, ]; first | omega | (ring_nf; omega)) | omega | (simp [readAE, add1] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readAE, add1] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bv free n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readB, add2, ]; first | omega | (ring_nf; omega)) | omega | (simp [readB, add2] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readB, add2] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (be free n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readBE, add3, ]; first | omega | (ring_nf; omega)) | omega | (simp [readBE, add3] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readBE, add3] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (cv free n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readC, add4, ]; first | omega | (ring_nf; omega)) | omega | (simp [readC, add4] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readC, add4] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ce free n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readCE, add5, ]; first | omega | (ring_nf; omega)) | omega | (simp [readCE, add5] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readCE, add5] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rec free n (bandSize n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readRec, add6, ]; first | omega | (ring_nf; omega)) | omega | (simp [readRec, add6] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readRec, add6] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bandSize n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readG, par17, ]; first | omega | (ring_nf; omega)) | omega | (simp [readG, par17] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readG, par17] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (radix n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readM, par14, ]; first | omega | (ring_nf; omega)) | omega | (simp [readM, par14] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readM, par14] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (primeWindow n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readY, par18, ]; first | omega | (ring_nf; omega)) | omega | (simp [readY, par18] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readY, par18] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have ha := length_classList_le color x 0 1
  have hb := length_classList_le color x 1 1
  have hc := length_classList_le color x 2 (-1)
  have hnA := normalized.2.1.2.1.trans ha
  have hnB := normalized.2.2.1.2.1.trans hb
  have hnC := normalized.2.2.2.1.2.1.trans hc
  have hactualCount := EncodedColorPrimeCosts.count_mono (g := bandSize n) hnA hnB hnC
  have hcapacity : LightEncodedColorPrime.count n n n (bandSize n)=ColorBandBounds.count n (bandSize n) := by
    unfold LightEncodedColorPrime.count ColorBandBounds.count
    ring
  rw [hcapacity] at hactualCount
  have hactualWord := (Int.ofNat_le.mpr (EncodedColorPrimeCosts.word_mono
    (maxMod := maxMod n) (M := radix n) (y := primeWindow n) (U := U) hnA hnB hnC)).trans hwPrime
  have hPrime := (ReportingHostRelocation.meets
    (LightEncodedColorPrime.program_meets (d := d+1) (μ := μ₁) (free := prime free n (bandSize n))
      hw (lt_of_lt_of_le (by decide : 0 < 2) (primeWindow_ge_two n))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have hh := Nat.mul_le_mul_left 4 hactualCount; omega) hsPrime hactualWord hdPrime
      (LightColorBands.class_bounded color x 0 1 (by norm_num) hbound)
      (LightColorBands.class_bounded color x 1 1 (by norm_num) hbound)
      (LightColorBands.class_bounded color x 2 (-1) (by norm_num) hbound) normalized
      (BandPrimeScales.resource_modulus_bound hR)) LightEncodedColorNormalize.program).append [body 45 70]
  have hPrimeBound := hPrime.mono_time (EncodedColorPrimeCosts.time_mono hnA hnB hnC)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hPrimeBound _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hPrimeBound ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro p ν ⟨hp,primes,keptPrime⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (prime free n (bandSize n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have normalized' := normalized.keep keptPrime ha hb hc hav hae hbv hbe hcv hce htables hrecords
    (by change normalizedEnd free n (bandSize n) ≤ prime free n (bandSize n); unfold prime; omega)
  refine ⟨rfl,⟨?_,A,hsA,B,hsB,C,hsC,?_,normalized',primes⟩,?_⟩
  · exact heads.of_kept keptPrime (by simpa [normalizedHeads] using hfree)
  · exact (keptPrime _ (by unfold prime; omega)).trans hcount
  · intro i hi
    exact (keptPrime i (by omega)).trans (keptNorm i hi)


end ThreeSum.LightEncodedColorPrimeHost
end


