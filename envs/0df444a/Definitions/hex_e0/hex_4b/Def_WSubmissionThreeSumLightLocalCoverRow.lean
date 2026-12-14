-- Prove2me | Definitions.hex_e0.hex_4b.Def_WSubmissionThreeSumLightLocalCoverRow
-- name    : WSubmissionThreeSumLightLocalCoverRow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:04:23.990537+00:00
-- url     : https://prove2.me/theorems/e04b6f9b-72fd-520b-a1d7-3a4294278404
-- title:
--   W module Submission.ThreeSum.LightLocalCoverRow
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_11.hex_ee.Def_WSubmissionThreeSumLightPairFlags
import Definitions.hex_44.hex_db.Def_WSubmissionThreeSumLightSupportMark
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual construction of one retained local-cover row

The program constructs all pair keys and trimming flags, clears the output
row, and marks exactly the keys with retained representations. Repeated
representations are handled by the support operation. Earlier matrix rows
and inputs below the scratch boundary are preserved.
-/

namespace ThreeSum.LightLocalCoverRow

open Light

def body (pPair pSupport : ℕ) : Stmt :=
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 10,v 6,v 7,v 8,v 9] 11 ;;
  .call pSupport [v 10,v 10 +' v 6 *' v 6,v 5,v 6 *' v 6,v 8 *' v 8] 11

def time (L n p : ℕ) : ℕ :=
  LightPairFlags.time L n+LightSupportMark.time (n*n) (p*p)+100

structure Procs (P : Program) (pMain : ℕ) where
  pPair : ℕ
  pDivide : ℕ
  pDot : ℕ
  pTrim : ℕ
  pSupport : ℕ
  pFill : ℕ
  pair : P[pPair]? = some (LightPairFlags.body pDivide pDot pTrim)
  divide : P[pDivide]? = some LightSmallDivide.body
  dot : P[pDot]? = some LightBooleanDot.body
  trim : P[pTrim]? = some LightTrimTest.body
  support : P[pSupport]? = some (LightSupportMark.body pFill)
  fill : P[pFill]? = some fillBody
  main : P[pMain]? = some (body pPair pSupport)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {bitPtr leftPtr rightPtr leftHist rightHist dst n L p cap keys : ℕ}
    (bits : ℕ → ℕ → ℕ) (left right leftCount rightCount : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hn : 0 < n) (hp : 0 < p)
    (hbits : bitPtr+n*L ≤ keys) (hleft : leftPtr+n ≤ keys) (hright : rightPtr+n ≤ keys)
    (hleftHist : leftHist+p ≤ keys) (hrightHist : rightHist+p ≤ keys)
    (hdst : dst+p*p ≤ keys) (hspace : keys+2*(n*n) ≤ lim.space)
    (hword : (LightPairFlags.word L n p cap : ℤ) ≤ lim.word)
    (hbitsRead : ∀ i < n, ∀ j < L, μ (bitPtr+i*L+j) = (bits i j : ℤ))
    (hbitsValue : ∀ i < n, ∀ j < L, bits i j ≤ 1)
    (hleftRead : ∀ i < n, μ (leftPtr+i) = (left i : ℤ))
    (hrightRead : ∀ i < n, μ (rightPtr+i) = (right i : ℤ))
    (hleftLt : ∀ i < n, left i < p) (hrightLt : ∀ i < n, right i < p)
    (hleftCount : ∀ r < p, μ (leftHist+r) = (leftCount r : ℤ))
    (hrightCount : ∀ r < p, μ (rightHist+r) = (rightCount r : ℤ))
    (hleftBound : ∀ r < p, leftCount r ≤ n) (hrightBound : ∀ r < p, rightCount r ≤ n) :
    Meets lim P pMain d [bitPtr,leftPtr,rightPtr,leftHist,rightHist,dst,n,L,p,cap,keys] μ (time L n p)
      (fun _ μ' =>
        (∀ r < p*p, μ' (dst+r) =
          (LightSupportMark.bit (LightPairFlags.pairKey n p left right)
            (LightPairFlags.pairFlag L n cap bits left right leftCount rightCount) r (n*n) : ℤ)) ∧
        KeptBut μ μ' keys dst (p*p)) := by
  have hbudget (x : ℕ) (hx : x ≤ LightPairFlags.word L n p cap) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hnWord := hbudget n (by unfold LightPairFlags.word; omega)
  have hpWord := hbudget p (by unfold LightPairFlags.word; omega)
  have hLWord := hbudget L (by unfold LightPairFlags.word; omega)
  have hcapWord := hbudget cap (by unfold LightPairFlags.word; omega)
  have heWord := hbudget (n*n) (by unfold LightPairFlags.word; omega)
  have htWord := hbudget (p*p) (by unfold LightPairFlags.word; omega)
  have h1Word := hbudget 1 (by unfold LightPairFlags.word; omega)
  have heWordZ : (n : ℤ)*n ≤ lim.word := by exact_mod_cast heWord
  have htWordZ : (p : ℤ)*p ≤ lim.word := by exact_mod_cast htWord
  apply Meets.of_body S.main
  unfold body time
  have hpair := LightPairFlags.meets (d := d+1) (μ := μ) (bitPtr := bitPtr)
    (leftPtr := leftPtr) (rightPtr := rightPtr) (leftHist := leftHist) (rightHist := rightHist)
    (dst := keys) (n := n) (L := L) (p := p) (cap := cap)
    S.pair S.divide S.dot S.trim bits left right leftCount rightCount
    hw (by omega) hn hp hbits hleft hright hleftHist hrightHist hspace hword
    hbitsRead hbitsValue hleftRead hrightRead hleftLt hrightLt hleftCount hrightCount hleftBound hrightBound
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpair _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpair) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPairFlags.time,LightPairFlags.roundTime,LightBooleanDot.time, LightTrimTest.time,LightSupportMark.time,LightSupportMark.markTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightPairFlags.time,LightPairFlags.roundTime,LightBooleanDot.time, LightTrimTest.time,LightSupportMark.time,LightSupportMark.markTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightPairFlags.time,LightPairFlags.roundTime,LightBooleanDot.time, LightTrimTest.time,LightSupportMark.time,LightSupportMark.markTime] <;> omega)
    on_goal -1 => (rintro value₀ μ₁ ⟨hkeys,hflags,hkept₀⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hkeyLt : ∀ i < n*n, LightPairFlags.pairKey n p left right i < p*p := by
    intro i hi
    have hq : i/n < n := (Nat.div_lt_iff_lt_mul hn).mpr hi
    have hr := Nat.mod_lt i hn
    have hl := hleftLt _ hq
    have hh := hrightLt _ hr
    unfold LightPairFlags.pairKey
    nlinarith
  have hs := LightSupportMark.meets (d := d+1) (μ := μ₁)
    (keys := keys) (flags := keys+n*n) (dst := dst) (n := n*n) (p := p*p)
    S.support S.fill (LightPairFlags.pairKey n p left right)
    (LightPairFlags.pairFlag L n cap bits left right leftCount rightCount)
    hw (by omega) (by omega) (by omega) (by omega) (Or.inr hdst) (Or.inr (by omega))
    hkeys hflags hkeyLt h1Word
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPairFlags.time,LightPairFlags.roundTime,LightBooleanDot.time, LightTrimTest.time,LightSupportMark.time,LightSupportMark.markTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightPairFlags.time,LightPairFlags.roundTime,LightBooleanDot.time, LightTrimTest.time,LightSupportMark.time,LightSupportMark.markTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightPairFlags.time,LightPairFlags.roundTime,LightBooleanDot.time, LightTrimTest.time,LightSupportMark.time,LightSupportMark.markTime] <;> omega)
    on_goal -1 => (rintro value₁ μ₂ ⟨hrow,hkept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hrow,?_⟩
  intro a ⟨ha,hout⟩
  change μ₂ a = μ a
  rw [hkept₁ a hout]
  exact hkept₀ a (Or.inl ha)

def program : Program :=
  [body 1 5,LightPairFlags.body 2 3 4,LightSmallDivide.body,LightBooleanDot.body,
    LightTrimTest.body,LightSupportMark.body 6,fillBody]

def programProcs : Procs program 0 := ⟨1,2,3,4,5,6,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem time_bound (L n p : ℕ) : time L n p ≤ 600*(n*n+1)*(L+n+p*p+1) := by
  have ht := LightPairFlags.time_bound L n
  unfold time LightSupportMark.time LightSupportMark.markTime fillTime
  nlinarith

end ThreeSum.LightLocalCoverRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


