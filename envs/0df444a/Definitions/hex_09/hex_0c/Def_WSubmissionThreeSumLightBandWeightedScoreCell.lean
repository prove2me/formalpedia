-- Prove2me | Definitions.hex_09.hex_0c.Def_WSubmissionThreeSumLightBandWeightedScoreCell
-- name    : WSubmissionThreeSumLightBandWeightedScoreCell
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:02:43.835741+00:00
-- url     : https://prove2.me/theorems/090c22d5-fdfc-5fdd-85a6-f9d8ab07e03f
-- title:
--   W module Submission.ThreeSum.LightBandWeightedScoreCell
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_ae.hex_56.Def_WSubmissionThreeSumLightBandWeightedScoreSlice
import Definitions.hex_d2.hex_ba.Def_WSubmissionThreeSumBandCandidateRowsMemory
import Definitions.hex_2d.hex_86.Def_WSubmissionThreeSumReportingHostRelocation
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Compute one flagged owner's weighted modular score

The actual record supplies its three band indices. This routine computes
their truncated lengths and invokes the existing exact counting program on
those slices. An unflagged record contributes zero without a counting call.
-/

namespace ThreeSum.LightBandWeightedScoreCell

open Light BandCandidateRows BandWeightedScore

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def body (pLength pScore : ℕ) : Stmt :=
  .set 12 (M (v 7)) ;;
  .ite (v 12 =' k 1)
    (.set 13 (M (v 7 +' k 1)) ;;
     .set 14 (M (v 7 +' k 2)) ;;
     .set 15 (M (v 7 +' k 3)) ;;
     .call pLength [v 3,v 6,v 13] 16 ;;
     .call pLength [v 4,v 6,v 14] 17 ;;
     .call pLength [v 5,v 6,v 15] 18 ;;
     .call pScore [v 0 +' v 13 *' v 6,v 1 +' v 14 *' v 6,v 2 +' v 15 *' v 6,
       v 16,v 17,v 18,v 8,v 6,v 9,v 10,v 11] 0)
    (.set 0 (k 0))

def time (maxMod g s U : ℕ) : ℕ :=
  3*LightBandWeightedScoreSlice.time+LightWeightedScore.runtimeTime maxMod g g g s U+250

def word (maxMod nA nB nC g s U : ℕ) : ℕ :=
  LightWeightedScore.word maxMod g s U+nA+nB+nC+g+8

theorem score_time_le {nA nB nC g : ℕ} (maxMod s U : ℕ)
    (hA : nA ≤ g) (hB : nB ≤ g) (hC : nC ≤ g) :
    LightWeightedScore.runtimeTime maxMod nA nB nC s U ≤
      LightWeightedScore.runtimeTime maxMod g g g s U := by
  have hta := Nat.mul_le_mul_right (LightResidues.residueBudget U+30) hA
  have htb := Nat.mul_le_mul_right (LightResidues.residueBudget U+30) hB
  have htc := Nat.mul_le_mul_right (LightResidues.residueBudget U+30) hC
  have hc : LightModuloCounts.time maxMod nA nB nC U ≤ LightModuloCounts.time maxMod g g g U := by
    unfold LightModuloCounts.time LightResidueHistogram.time LightHistogram.histogramTime
      LightHistogram.countTime LightResidues.residuesTime LightLookupSum.time
    omega
  have hs := Nat.mul_le_mul_left s (Nat.add_le_add_right
    (Nat.add_le_add_right hc (LightWeightedScore.jointTime maxMod)) 100)
  unfold LightWeightedScore.runtimeTime LightWeightedScore.time
  omega

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {a b c nA nB nC g rec q aux s free maxMod U : ℕ}

theorem meets {pMain pLength pScore : ℕ} (S : LightWeightedScore.Procs P pScore)
    (hmain : P[pMain]?=some (body pLength pScore))
    (hlength : P[pLength]?=some LightBandWeightedScoreSlice.body)
    (primes : ℕ → ℕ) (r : Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+Nat.clog 2 maxMod+5 ≤ lim.depth)
    (hg : 0 < g) (hq : 0 < q) (hqmax : q ≤ maxMod)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrec : rec+4 ≤ free) (haux : aux+s ≤ free)
    (hspace : LightWeightedScore.space free maxMod g U ≤ lim.space)
    (hword : (word maxMod nA nB nC g s U : ℤ) ≤ lim.word)
    (hrecord : Seg μ rec r.cells) (hflag : r.flag=0 ∨ r.flag=1)
    (hvalid : r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i)=(primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i=primes j → i=j)
    (hproduct : ∀ i < s, q*primes i ≤ maxMod) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,g,rec,q,aux,s,free] μ (time maxMod g s U)
      (fun result ν => result=(block primes s q nA nB nC g
        (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) r : ℤ) ∧ Kept μ ν free) := by
  have hbudget (k : ℕ) (hk : k ≤ word maxMod nA nB nC g s U) : (k : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hk).trans hword
  have hscoreWord := hbudget (LightWeightedScore.word maxMod g s U) (by unfold word; omega)
  have hlenAWord := hbudget (nA+g+4) (by unfold word; omega)
  have hlenBWord := hbudget (nB+g+4) (by unfold word; omega)
  have hlenCWord := hbudget (nC+g+4) (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  have hgWord := hbudget g (by unfold word; omega)
  have hflagLe : r.flag ≤ 1 := by rcases hflag with hh | hh <;> omega
  have hflagWord : (r.flag : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hflagLe).trans h1Word
  have hfree : free ≤ lim.space := by
    have hh := (le_max_right _ _).trans hspace
    change free+(Nat.log 2 (maxMod+1)+2) ≤ lim.space at hh
    omega
  obtain ⟨hfRead,haRead,hbRead,hcRead⟩ := record_fields hrecord
  have hrec1Addr : ((rec : ℤ)+1).toNat=rec+1 := by omega
  have hrec2Addr : ((rec : ℤ)+2).toNat=rec+2 := by omega
  have hrec3Addr : ((rec : ℤ)+3).toNat=rec+3 := by omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (r.flag : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfRead] <;> first | omega | (ring_nf; omega)) | omega | (simp [hfRead] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hfRead] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((r.flag : ℤ)=1) (fun hf => ?_) (fun hf => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hfNat : r.flag=1 := by omega
    obtain ⟨hstartA,hstartB,hstartC⟩ := hvalid hfNat
    have hAi : r.a ≤ nA := (Nat.le_mul_of_pos_right r.a hg).trans hstartA
    have hBi : r.b ≤ nB := (Nat.le_mul_of_pos_right r.b hg).trans hstartB
    have hCi : r.c ≤ nC := (Nat.le_mul_of_pos_right r.c hg).trans hstartC
    have hAiWord := hbudget r.a (by unfold word; omega)
    have hBiWord := hbudget r.b (by unfold word; omega)
    have hCiWord := hbudget r.c (by unfold word; omega)
    have hApWord : (r.a : ℤ)*(g : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show r.a*g ≤ lim.space by omega) : (r.a : ℤ)*(g : ℤ) ≤ lim.space).trans hw
    have hBpWord : (r.b : ℤ)*(g : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show r.b*g ≤ lim.space by omega) : (r.b : ℤ)*(g : ℤ) ≤ lim.space).trans hw
    have hCpWord : (r.c : ℤ)*(g : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show r.c*g ≤ lim.space by omega) : (r.c : ℤ)*(g : ℤ) ≤ lim.space).trans hw
    have hApN : (0 : ℤ) ≤ (r.a : ℤ)*(g : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hBpN : (0 : ℤ) ≤ (r.b : ℤ)*(g : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hCpN : (0 : ℤ) ≤ (r.c : ℤ)*(g : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hAend := end_le (g := g) hstartA
    have hBend := end_le (g := g) hstartB
    have hCend := end_le (g := g) hstartC
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (r.a : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haRead,hrec1Addr] <;> first | omega | (ring_nf; omega)) | omega | (simp [haRead,hrec1Addr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, haRead,hrec1Addr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (r.b : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbRead,hrec2Addr] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbRead,hrec2Addr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hbRead,hrec2Addr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (r.c : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcRead,hrec3Addr] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcRead,hrec3Addr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hcRead,hrec3Addr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartA hlenAWord _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartA hlenAWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro va μ₁ ⟨hva,hmemA⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartB hlenBWord _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartB hlenBWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro vb μ₂ ⟨hvb,hmemB⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartC hlenCWord _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightBandWeightedScoreSlice.meets (d := d+1) hlength hg hstartC hlenCWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro vc μ₃ ⟨hvc,hmemC⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₃
    have hcall := (S.meets (d := d+1) (a := a+r.a*g) (b := b+r.b*g) (c := c+r.c*g)
      (nA := length nA g r.a) (nB := length nB g r.b) (nC := length nC g r.c)
      primes hw hq hqmax (by omega) (by omega) (by omega) haux
      (length_le ..) (length_le ..) (length_le ..) hspace hscoreWord (by omega)
      (fun i hi => by rw [Nat.add_assoc]; exact hA _ (position_lt hi))
      (fun i hi => by rw [Nat.add_assoc]; exact hB _ (position_lt hi))
      (fun i hi => by rw [Nat.add_assoc]; exact hC _ (position_lt hi)) hread hprime hinj hproduct).mono_time
        (score_time_le maxMod s U (length_le ..) (length_le ..) (length_le ..))
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hva,hvb,hvc] <;> first | omega | (ring_nf; omega)) | omega | (simp [hva,hvb,hvc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hva,hvb,hvc] <;> omega)
      on_goal -1 => (rintro value ν ⟨hvalue,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨?_,hkeep⟩
    change value=_
    rw [hvalue,block,if_pos hfNat]
    simp only [Nat.add_assoc]
  · (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by rw [block,if_neg (show r.flag ≠ 1 by omega)]; rfl,fun _ _ => rfl⟩

def program : Program := LightWeightedScore.program ++
  [LightBandWeightedScoreSlice.body,body 14 0]

theorem program_length : program.length=16 := rfl

def programProcs : LightWeightedScore.Procs program 0 where
  pCount := 2
  pJoint := 1
  count :=
    { pCapacity := 3, pHist := 4, pCyclic := 8, pResidues := 5, pEmod := 6,
      pHistogram := 7, pMultiply := 9, pHalf := 10, pLinear := 11, pFill := 12, pLookup := 13,
      main := rfl, capacity := rfl, hist := rfl, residues := rfl, emod := rfl,
      histogram := rfl, cyclic := rfl, multiply := ⟨rfl,rfl,rfl,rfl⟩, lookup := rfl }
  main := rfl
  joint := rfl

end ThreeSum.LightBandWeightedScoreCell
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


