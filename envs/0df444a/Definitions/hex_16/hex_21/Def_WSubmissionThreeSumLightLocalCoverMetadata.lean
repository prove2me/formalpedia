-- Prove2me | Definitions.hex_16.hex_21.Def_WSubmissionThreeSumLightLocalCoverMetadata
-- name    : WSubmissionThreeSumLightLocalCoverMetadata
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:21:24.401114+00:00
-- url     : https://prove2.me/theorems/1621c398-7c9d-563b-b80e-3f82d8170e9c
-- title:
--   W module Submission.ThreeSum.LightLocalCoverMetadata
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_73.hex_8a.Def_WSubmissionThreeSumLightLocalCoverSetup
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Stored dimensions and pointers for the actual local cover

The twelve header fields are: L, 2h, schedule length, candidate count,
schedule coefficients, selected candidate indices, left counts, right
counts, candidate coefficients, cover matrix, first reusable address, p².
All values are computed from h, p, the vertex count, and the layout base.
-/

namespace ThreeSum.LightLocalCoverMetadata

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout
open LightLocalCoverSetup (word)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

def nextFree (base h : ℕ) : ℕ := scheduleMaps base h+scheduleSize h*(2*(512*h))

def values (base h : ℕ) : List ℤ :=
  [512*h,2*h,scheduleSize h,rows h,scheduleMaps base h,candidates base h,
    hist0 base h,hist1 base h,maps base h,matrixPtr base h,nextFree base h,cols h]

def body (pPower pLog : ℕ) : Stmt :=
  .set 5 (k 512 *' v 0) ;;
  .set 6 (k 2 *' v 5) ;;
  .call pPower [v 1,v 6] 7 ;;
  .set 8 (v 1 *' v 1) ;;
  .call pLog [v 8] 9 ;;
  .set 10 (k 320 *' (k 2 *' v 0 +' k 1) *' (v 9 +' k 1)) ;;
  .set 11 (v 3 +' v 2) ;;
  .set 12 (v 11 +' v 2 *' v 5) ;;
  .set 13 (v 12 +' v 7 *' v 6) ;;
  .set 14 (v 13 +' k 2 *' v 2) ;;
  .set 15 (v 14 +' k 2 *' v 2) ;;
  .set 16 (v 15 +' v 7 *' v 1) ;;
  .set 17 (v 16 +' v 7 *' v 1) ;;
  .set 18 (v 17 +' v 7 *' v 8) ;;
  .set 19 (v 18 +' v 8 +' v 7 +' v 10) ;;
  .set 20 (v 18 +' v 8 +' v 7) ;;
  .set 21 (v 19 +' v 10 *' v 6) ;;
  .set 22 (k 2 *' v 0) ;;
  .store (v 4) (v 5) ;;
  .store (v 4 +' k 1) (v 22) ;;
  .store (v 4 +' k 2) (v 10) ;;
  .store (v 4 +' k 3) (v 7) ;;
  .store (v 4 +' k 4) (v 19) ;;
  .store (v 4 +' k 5) (v 20) ;;
  .store (v 4 +' k 6) (v 15) ;;
  .store (v 4 +' k 7) (v 16) ;;
  .store (v 4 +' k 8) (v 12) ;;
  .store (v 4 +' k 9) (v 17) ;;
  .store (v 4 +' k 10) (v 21) ;;
  .store (v 4 +' k 11) (v 8) ;;
  .set 0 (v 21)

def time (h : ℕ) : ℕ := LightNatPower.time (2*(512*h))+log2Time (cols h)+1000

structure Procs (P : Program) (pMain : ℕ) where
  pPower : ℕ
  pLog : ℕ
  power : P[pPower]? = some LightNatPower.body
  log : P[pLog]? = some log2Body
  main : P[pMain]? = some (body pPower pLog)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {base h dst : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 ≤ lim.depth)
    (hout : dst+12 ≤ base)
    (hspace : space base h ≤ lim.space) (hword : (word h : ℤ) ≤ lim.word) :
    Meets lim P pMain d [h,localPrime h,vertices h,base,dst] μ (time h)
      (fun r ν => r = (nextFree base h : ℤ) ∧ Seg ν dst (values base h) ∧
        SameOutside μ ν dst 12) := by
  have hbudget (x : ℕ) (hx : x ≤ word h) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hbuildWord := hbudget (LightLocalCoverBuild.word h) (by unfold word; omega)
  have h1024Word := hbudget 1024 (by unfold word; omega)
  have hLWord := hbudget (512*h) (by unfold word; omega)
  have hNWord := hbudget (rows h) (by unfold word; omega)
  have hTWord := hbudget (scheduleSize h) (by unfold word; omega)
  have hcolsWord := hbudget (cols h) (by unfold word; omega)
  have hlogWord := hbudget (2*cols h+2) (by unfold word; omega)
  have hhostLe : LightLocalCoverHost.word h ≤ word h := by
    have hfirst : LightLocalCoverHost.word h ≤ LightLocalCoverBuild.word h := Nat.le_add_right ..
    have hsecond : LightLocalCoverBuild.word h ≤ word h := by unfold word; omega
    exact hfirst.trans hsecond
  have hcoreBudget (x : ℕ) (hx : x ≤ LightLocalCoverHost.word h) : (x : ℤ) ≤ lim.word :=
    hbudget x (hx.trans hhostLe)
  have hwidthWord := hcoreBudget (2*(512*h)) (by
    unfold LightLocalCoverHost.word LightWeightGather.word
    omega)
  have hnWord := hcoreBudget (vertices h) (by
    unfold LightLocalCoverHost.word LightLocalCoverCandidate.word
      LightPairFlags.word vertices
    omega)
  have hpWord := hcoreBudget (localPrime h) (by
    unfold LightLocalCoverHost.word LightLocalCoverCandidate.word
      LightPairFlags.word
    omega)
  have hcapWord := hcoreBudget (localBucketCap h) (by
    unfold LightLocalCoverHost.word LightLocalCoverCandidate.word
      LightPairFlags.word
    omega)
  have hwidthWordZ : (2 : ℤ)*(512*(h : ℤ)) ≤ lim.word := by exact_mod_cast hwidthWord
  have hLWordZ : (512 : ℤ)*h ≤ lim.word := by exact_mod_cast hLWord
  have hp2WordZ : (localPrime h : ℤ)*localPrime h ≤ lim.word := by
    simpa only [cols,Nat.cast_mul] using hcolsWord
  have hcolsEq : (cols h : ℤ) = (localPrime h : ℤ)*localPrime h := by
    simp only [cols,Nat.cast_mul]
  have hp2Nonneg : (0 : ℤ) ≤ (localPrime h : ℤ)*localPrime h := by positivity
  have hlogBound : Nat.log2 (localPrime h^2) ≤ cols h := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_self 2 (localPrime h^2)).trans (by simp [cols,pow_two])
  have hlogResultWord : ((Nat.log2 (localPrime h^2)+1 : ℕ) : ℤ) ≤ lim.word := by
    apply hbudget
    unfold word
    omega
  have hscale : 320*(2*h+1) ≤ scheduleSize h := by
    change 320*(2*h+1) ≤ 320*(2*h+1)*(Nat.log2 (localPrime h^2)+1)
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hscaleWord : ((320*(2*h+1) : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hscale).trans hTWord
  have hscaleWordZ : (320 : ℤ)*(2*(h : ℤ)+1) ≤ lim.word := by exact_mod_cast hscaleWord
  have hroundWordZ : (320 : ℤ)*(2*(h : ℤ)+1)*(Nat.log2 (localPrime h^2)+1) ≤ lim.word := by
    simpa only [scheduleSize,LocalHashMoments.scheduleLength,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat] using hTWord
  have hroundNonneg : (0 : ℤ) ≤ 320*(2*(h : ℤ)+1)*(Nat.log2 (localPrime h^2)+1) := by positivity
  have hworkSpace : work base h ≤ lim.space := (work_le_space base h).trans hspace
  have hschedSpace : scheduleMaps base h+scheduleSize h*(2*(512*h)) ≤ lim.space :=
    (schedule_end_le_space base h).trans hspace
  have hsmall (x : ℕ) (hx : x ≤ work base h) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hx.trans hworkSpace)).trans hw
  have hbitPtr := hsmall (bitPtr base h) (by
    unfold work matrixPtr hist1 hist0 raw1 raw0 maps
    omega)
  have hmaps := hsmall (maps base h) (by unfold work matrixPtr hist1 hist0 raw1 raw0; omega)
  have hraw0 := hsmall (raw0 base h) (by unfold work matrixPtr hist1 hist0 raw1; omega)
  have hraw1 := hsmall (raw1 base h) (by unfold work matrixPtr hist1 hist0; omega)
  have hhist0 := hsmall (hist0 base h) (by unfold work matrixPtr hist1; omega)
  have hhist1 := hsmall (hist1 base h) (by unfold work matrixPtr; omega)
  have hmatrix := hsmall (matrixPtr base h) (by unfold work; omega)
  have hwork := hsmall (work base h) le_rfl
  have hbase := hsmall base (by unfold work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr; omega)
  have hprodBits := hsmall (vertices h*(512*h)) (by
    unfold work matrixPtr hist1 hist0 raw1 raw0 maps
    omega)
  have hprodRows := hsmall (rows h*(2*(512*h))) (by
    unfold work matrixPtr hist1 hist0 raw1 raw0
    omega)
  have hprodRaw := hsmall (2*vertices h) (by unfold work matrixPtr hist1 hist0; omega)
  have hprodHist := hsmall (rows h*localPrime h) (by unfold work matrixPtr hist1; omega)
  have hprodMatrix := hsmall (rows h*cols h) (by unfold work; omega)
  have hprodBitsZ : (vertices h : ℤ)*(512*(h : ℤ)) ≤ lim.word := by exact_mod_cast hprodBits
  have hprodRowsZ : (rows h : ℤ)*(2*(512*(h : ℤ))) ≤ lim.word := by exact_mod_cast hprodRows
  have hprodHistZ : (rows h : ℤ)*localPrime h ≤ lim.word := by exact_mod_cast hprodHist
  have hprodMatrixZ : (rows h : ℤ)*((localPrime h : ℤ)*localPrime h) ≤ lim.word := by
    simpa only [cols,Nat.cast_mul] using hprodMatrix
  have hbitPtrZ : (base : ℤ)+vertices h ≤ lim.word := by
    simpa only [bitPtr,Nat.cast_add] using hbitPtr
  have hmapsZ : (bitPtr base h : ℤ)+(vertices h : ℤ)*(512*(h : ℤ)) ≤ lim.word := by
    simpa only [maps,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hmaps
  have hraw0Z : (maps base h : ℤ)+(rows h : ℤ)*(2*(512*(h : ℤ))) ≤ lim.word := by
    simpa only [raw0,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hraw0
  have hraw1Z : (raw0 base h : ℤ)+2*(vertices h : ℤ) ≤ lim.word := by
    simpa only [raw1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hraw1
  have hhist0Z : (raw1 base h : ℤ)+2*(vertices h : ℤ) ≤ lim.word := by
    simpa only [hist0,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hhist0
  have hhist1Z : (hist0 base h : ℤ)+(rows h : ℤ)*localPrime h ≤ lim.word := by
    simpa only [hist1,Nat.cast_add,Nat.cast_mul] using hhist1
  have hmatrixZ : (hist1 base h : ℤ)+(rows h : ℤ)*localPrime h ≤ lim.word := by
    simpa only [matrixPtr,Nat.cast_add,Nat.cast_mul] using hmatrix
  have hworkZ : (matrixPtr base h : ℤ)+(rows h : ℤ)*((localPrime h : ℤ)*localPrime h) ≤ lim.word := by
    simpa only [work,cols,Nat.cast_add,Nat.cast_mul] using hwork
  have hbitsNonneg : (0 : ℤ) ≤ (vertices h : ℤ)*(512*(h : ℤ)) := by positivity
  have hrowsNonneg : (0 : ℤ) ≤ (rows h : ℤ)*(2*(512*(h : ℤ))) := by positivity
  have hhistNonneg : (0 : ℤ) ≤ (rows h : ℤ)*localPrime h := by positivity
  have hmatrixNonneg : (0 : ℤ) ≤ (rows h : ℤ)*((localPrime h : ℤ)*localPrime h) := by positivity
  have hscheduleWord : (scheduleMaps base h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : scheduleMaps base h ≤ lim.space)).trans hw
  have hscheduleWordZ : (work base h : ℤ)+(localPrime h : ℤ)*localPrime h+(rows h : ℤ)+
      (scheduleSize h : ℤ) ≤ lim.word := by
    simpa only [scheduleMaps,LightCoverGreedy.total,cols,Nat.cast_add,Nat.cast_mul,
      Int.add_assoc] using hscheduleWord
  have hscheduleWork : work base h+cols h+rows h+scheduleSize h = scheduleMaps base h := by
    unfold scheduleMaps LightCoverGreedy.total
    omega

  have hbaseSpace : base ≤ lim.space := by
    unfold work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr at hworkSpace
    omega
  have hcandidateSpace : candidates base h ≤ lim.space := by
    unfold candidates LightCoverGreedy.out scheduleMaps LightCoverGreedy.total at *
    omega
  have hcandidateWord : (candidates base h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hcandidateSpace).trans hw
  have hcandidateWordZ : (work base h : ℤ)+(localPrime h : ℤ)*localPrime h+(rows h : ℤ) ≤ lim.word := by
    simpa only [candidates,LightCoverGreedy.out,cols,Nat.cast_add,Nat.cast_mul] using hcandidateWord
  have hnextWord : (nextFree base h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hschedSpace).trans hw
  have hnextWordZ : (scheduleMaps base h : ℤ)+(scheduleSize h : ℤ)*(2*(512*(h : ℤ))) ≤ lim.word := by
    simpa only [nextFree,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hnextWord
  have hproductWordZ : (scheduleSize h : ℤ)*(2*(512*(h : ℤ))) ≤ lim.word := by
    have hm : scheduleSize h*(2*(512*h)) ≤ lim.space := by omega
    exact (by exact_mod_cast hm : (scheduleSize h : ℤ)*(2*(512*(h : ℤ))) ≤ lim.space).trans hw
  have hproductNonneg : (0 : ℤ) ≤ (scheduleSize h : ℤ)*(2*(512*(h : ℤ))) := by positivity
  have htwoWord : ((2*h : ℕ) : ℤ) ≤ lim.word := by omega
  have htwoWordZ : (2 : ℤ)*h ≤ lim.word := by exact_mod_cast htwoWord
  apply Meets.of_body S.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (512*h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (2*(512*h) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hpowers : ∀ e ≤ 2*(512*h), (((localPrime h)^e : ℕ) : ℤ) ≤ lim.word := by
    intro e he
    have hp : (localPrime h)^e ≤ rows h := Nat.pow_le_pow_right (localPrime_pos h) he
    exact (Int.ofNat_le.mpr hp).trans hNWord
  have hpower := LightNatPower.meets (d := d+1) (b := localPrime h) (e := 2*(512*h))
    S.power μ hwidthWord hpowers
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpower _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpower) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    on_goal -1 => (rintro vc μ₁ ⟨hvc,hmem₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  have hvc' : vc = (rows h : ℤ) := hvc
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (cols h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,cols] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,cols] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,cols] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hl := log2_meets (d := d+1) (x := cols h) S.log μ hlogWord
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hl) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,cols] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,cols] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,cols] <;> omega)
    on_goal -1 => (rintro vl μ₂ ⟨hvl,hmem₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  have hvl' : vl = (Nat.log2 (localPrime h^2) : ℤ) := by
    simpa only [Nat.log2_eq_log_two,pow_two,cols] using hvl
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (scheduleSize h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hvl',scheduleSize,LocalHashMoments.scheduleLength] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hvl',scheduleSize,LocalHashMoments.scheduleLength] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,hvl',scheduleSize,LocalHashMoments.scheduleLength] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (bitPtr base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,bitPtr] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,bitPtr] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,bitPtr] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (maps base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,maps] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,maps] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,maps] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (raw0 base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,raw0,hvc'] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,raw0,hvc'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,raw0,hvc'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (raw1 base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,raw1] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,raw1] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,raw1] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (hist0 base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hist0] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hist0] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,hist0] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (hist1 base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hist1,hvc'] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hist1,hvc'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,hist1,hvc'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (matrixPtr base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,matrixPtr,hvc'] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,matrixPtr,hvc'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,matrixPtr,hvc'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (work base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,work,hvc',cols] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,work,hvc',cols] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,work,hvc',cols] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (scheduleMaps base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hscheduleWork,hvc',cols] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hscheduleWork,hvc',cols] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,hscheduleWork,hvc',cols] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (candidates base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,candidates,LightCoverGreedy.out,hvc',cols] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,candidates,LightCoverGreedy.out,hvc',cols] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,candidates,LightCoverGreedy.out,hvc',cols] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (nextFree base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,nextFree] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,nextFree] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,nextFree] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (2*h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst) (512*h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+1) (2*h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+2) (scheduleSize h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+3) (rows h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hvc'] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hvc'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,hvc'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+4) (scheduleMaps base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+5) (candidates base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+6) (hist0 base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+7) (hist1 base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+8) (maps base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+9) (matrixPtr base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+10) (nextFree base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+11) (cols h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (nextFree base h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · have hn : Seg μ dst [] := Seg.nil
    simpa [values] using
      ((((((((((((hn.snoc (512*h : ℕ)).snoc (2*h : ℕ)).snoc (scheduleSize h : ℕ)).snoc
        (rows h : ℕ)).snoc (scheduleMaps base h : ℕ)).snoc (candidates base h : ℕ)).snoc
        (hist0 base h : ℕ)).snoc (hist1 base h : ℕ)).snoc (maps base h : ℕ)).snoc
        (matrixPtr base h : ℕ)).snoc (nextFree base h : ℕ)).snoc (cols h : ℕ))
  · have hp : SameOutside μ μ dst 12 := SameOutside.refl
    exact ((((((((((((hp.update (by omega : dst ≤ dst ∧ dst < dst+12) (512*h : ℕ)).update
      (by omega : dst ≤ dst+1 ∧ dst+1 < dst+12) (2*h : ℕ)).update
      (by omega : dst ≤ dst+2 ∧ dst+2 < dst+12) (scheduleSize h : ℕ)).update
      (by omega : dst ≤ dst+3 ∧ dst+3 < dst+12) (rows h : ℕ)).update
      (by omega : dst ≤ dst+4 ∧ dst+4 < dst+12) (scheduleMaps base h : ℕ)).update
      (by omega : dst ≤ dst+5 ∧ dst+5 < dst+12) (candidates base h : ℕ)).update
      (by omega : dst ≤ dst+6 ∧ dst+6 < dst+12) (hist0 base h : ℕ)).update
      (by omega : dst ≤ dst+7 ∧ dst+7 < dst+12) (hist1 base h : ℕ)).update
      (by omega : dst ≤ dst+8 ∧ dst+8 < dst+12) (maps base h : ℕ)).update
      (by omega : dst ≤ dst+9 ∧ dst+9 < dst+12) (matrixPtr base h : ℕ)).update
      (by omega : dst ≤ dst+10 ∧ dst+10 < dst+12) (nextFree base h : ℕ)).update
      (by omega : dst ≤ dst+11 ∧ dst+11 < dst+12) (cols h : ℕ))

def program : Program := [body 1 2,LightNatPower.body,log2Body]
def programProcs : Procs program 0 := ⟨1,2,rfl,rfl,rfl⟩

end ThreeSum.LightLocalCoverMetadata
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


