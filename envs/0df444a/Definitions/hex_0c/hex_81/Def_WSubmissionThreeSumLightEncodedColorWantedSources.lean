-- Prove2me | Definitions.hex_0c.hex_81.Def_WSubmissionThreeSumLightEncodedColorWantedSources
-- name    : WSubmissionThreeSumLightEncodedColorWantedSources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:01:02.884136+00:00
-- url     : https://prove2.me/theorems/0c814212-bfba-509f-8505-6cd28071f71c
-- title:
--   W module Submission.ThreeSum.LightEncodedColorWantedSources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7b.hex_13.Def_WSubmissionThreeSumLightEncodedColorFiniteSources
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Execute wanted records and shared original source banks consecutively -/

namespace ThreeSum.LightEncodedColorWantedSources

open Light Scales TrimScales BandScales

set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

/-- h,J,cut,A-incidences,length,P,M,cover base,B value/header,C value/header,g. -/
def body (pWanted pSources : ℕ) : Stmt :=
  .call pWanted [v 0,v 1,v 3,v 4,v 5,v 6,v 7] 13 ;;
  .call pSources [v 0,v 1,v 2,v 8,v 9,v 10,v 11,v 12,v 5,v 13,v 7] 0

def joined : Program := ReportingHostRelocation.program LightGuardedWanted.program LightEncodedColorSources.program
def program : Program := joined ++ [body 98 179]

theorem program_length : program.length=181 := rfl

def args (a free bv be cv ce n p M len : ℕ) : List ℤ :=
  [microHalf (inputBits n),blockCount (inputBits n),mu n,a,len,p,M,free,bv,be,cv,ce,bandSize n]

def time (n p M U : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  LightGuardedWanted.time p M (microHalf (inputBits n)) (blockCount (inputBits n)) U xs+
    EncodedColorSourcesCosts.time n p U M+400

def space (free n p M U : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  max (LightGuardedWanted.space free p M (microHalf (inputBits n)) (blockCount (inputBits n)) U xs)
    (SourceFiniteCosts.space (LightEncodedColorFiniteSources.base free n p M xs) n p U M)

def word (n p M U len : ℕ) : ℕ :=
  max (LightGuardedWanted.word p M (microHalf (inputBits n)) (blockCount (inputBits n)) U len)
    (SourceFiniteCosts.word n p U M)

def depth (n M len : ℕ) : ℕ :=
  max (512*microHalf (inputBits n)+blockCount (inputBits n)+Nat.clog 2 M+3*len+13)
    (256*mu n+18)

variable {lim : Limits} {d : ℕ}

theorem program_meets {μ : ℕ → ℤ} {a free av ae bv be cv ce tables rec vals n p U M : ℕ} [NeZero M]
    {originalA originalB originalC A B C xs : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {rA : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+depth n M xs.length ≤ lim.depth)
    (hn : 0 < n) (hp : 0 < p)
    (hA : originalA.length ≤ n) (hB : originalB.length ≤ n) (hC : originalC.length ≤ n)
    (ha : a+xs.length ≤ free)
    (hav : av+n ≤ free) (hae : ae+2+2*n ≤ free)
    (hbv : bv+n ≤ free) (hbe : be+2+2*n ≤ free)
    (hcv : cv+n ≤ free) (hce : ce+2+2*n ≤ free)
    (htables : tables+ColorBandBounds.count n (bandSize n) ≤ free)
    (hrecords : rec+4*ColorBandBounds.count n (bandSize n) ≤ free)
    (hcatalog : LightBandRawA.space vals (ColorBandBounds.count n (bandSize n)) (bandSize n) ≤ free)
    (hspace : space free n p M U xs ≤ lim.space)
    (hword : (word n p M U xs.length : ℤ) ≤ lim.word)
    (hread : Seg μ a xs) (hvalues : ∀ z ∈ xs, |z| ≤ (U : ℤ))
    (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ)) (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (H : SourceFiniteData.Normalized μ av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
      originalA originalB originalC A B C hsA hsB hsC rA) :
    Meets lim program 180 d (args a free bv be cv ce n p M xs.length) μ (time n p M U xs)
      (fun r ν =>
        SourceFiniteData.Normalized ν av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
          originalA originalB originalC A B C hsA hsB hsC rA ∧
        SourceFiniteData.Stored ν (LightEncodedColorFiniteSources.base free n p M xs) (bandSize n) p
          (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) B C
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n)) : ℤ) r ∧
        LightCoverKeyData.Stored ν free (microHalf (inputBits n)) (blockCount (inputBits n)) ∧
        LightWantedSetup.Output ν
          (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length) M
          (LightGuardedWanted.left p xs) (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
          (3*xs.length) (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n))) ∧
        M*(ν (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length)).toNat ≤
          3*xs.length*LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)) ∧
        Seg ν (LightCoverKeyData.keyEnd free (microHalf (inputBits n)) (blockCount (inputBits n)))
          (RawAKeyLists.keys p xs) ∧ Kept μ ν free) := by
  have hsWanted : LightGuardedWanted.space free p M (microHalf (inputBits n))
      (blockCount (inputBits n)) U xs ≤ lim.space := (le_max_left _ _).trans hspace
  have hsSource : SourceFiniteCosts.space (LightEncodedColorFiniteSources.base free n p M xs) n p U M ≤
      lim.space := (le_max_right _ _).trans hspace
  have hwWanted : (LightGuardedWanted.word p M (microHalf (inputBits n))
      (blockCount (inputBits n)) U xs.length : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwSource : (SourceFiniteCosts.word n p U M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hdWanted : d+1+512*microHalf (inputBits n)+blockCount (inputBits n)+Nat.clog 2 M+3*xs.length+12 ≤
      lim.depth := by unfold depth at hd; omega
  have hdSource : d+1+256*mu n+17 ≤ lim.depth := by unfold depth at hd; omega
  have hbase := LightEncodedColorFiniteSources.free_le_base free n p M xs
  have hheader : LightGuardedWanted.wantedFree free (microHalf (inputBits n))
      (blockCount (inputBits n)) xs.length+4 ≤ LightEncodedColorFiniteSources.base free n p M xs :=
    EncodedColorWantedData.header_le_nextFree ..
  apply Meets.of_body (p := 180) (by rfl : program[180]?=some (body 98 179))
  unfold body args time
  have hWanted := ((LightGuardedWanted.program_meets (d := d+1) (μ := μ) (a := a) (free := free)
    xs hw hp ha hsWanted hwWanted hdWanted hread hvalues).append
      (LightEncodedColorSources.program.map (ReportingHostRelocation.relocate 99))).append [body 98 179]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hWanted _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hWanted) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro out μ₁ ⟨hout,wanted,hcount,cover,lifts,kept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have H₁ := H.keep kept hA hB hC hav hae hbv hbe hcv hce htables hrecords hcatalog
  have hSources := (ReportingHostRelocation.meets
    (LightEncodedColorFiniteSources.program_meets (d := d+1) (μ := μ₁) (free := free) (p := p) (U := U) (M := M)
      (xs := xs) hw hdSource hn hp hA hB hC hav hae hbv hbe hcv hce htables hrecords hcatalog
      hsSource hwSource hboundB hboundC H₁ cover wanted) LightGuardedWanted.program).append [body 98 179]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hSources _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hSources) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightEncodedColorFiniteSources.args,hout] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightEncodedColorFiniteSources.args,hout] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightEncodedColorFiniteSources.args,hout] <;> omega)
    on_goal -1 => (rintro r ν ⟨normalized,sources,cover',wanted',kept'⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨normalized,sources,cover',wanted',?_,?_,?_⟩
  · dsimp only
    rw [kept' _ (by omega)]
    exact hcount
  · apply lifts.of_kept kept'
    rw [RawAKeyLists.keys_length]
    unfold LightGuardedWanted.wantedFree at hheader
    omega
  · intro q hq
    exact (kept' q (hq.trans_le hbase)).trans (kept q hq)

end ThreeSum.LightEncodedColorWantedSources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


