-- Prove2me | Definitions.hex_d4.hex_89.Def_WSubmissionWeightedGlobalLightTernarySeedScore
-- name    : WSubmissionWeightedGlobalLightTernarySeedScore
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:50:41.362438+00:00
-- url     : https://prove2.me/theorems/d489a6b4-1f66-5ac1-823a-3cc7c44c1932
-- title:
--   W module Submission.Weighted.Global.LightTernarySeedScore
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_68.hex_28.Def_WSubmissionThreeSumLightStoredSpan
import Definitions.hex_2c.hex_bc.Def_WSubmissionThreeSumLightTernaryAppendKeys
import Definitions.hex_61.hex_15.Def_WSubmissionThreeSumLightTernaryWantedBatch
import Definitions.hex_b2.hex_11.Def_WSubmissionThreeSumLightOriginalCollisionScore
import Definitions.hex_86.hex_74.Def_WSubmissionWeightedGlobalLightTernaryTensorDriver
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! One actual extension-menu candidate. The span test sees only the first J
physical digit coefficients, while the three original hash calls see all
J+2 physical coefficients, including the two tags. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalSeedScore
open Light
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/-- 40 arguments, indexed as follows.
0 physical menu; 1 seed; 2 J; 3 span catalog; 4 catalog rows; 5 p; 6 p^j;
7 B matrix; 8 old B keys; 9 new B keys; 10 nB;
11 C matrix; 12 old C keys; 13 new C keys; 14 nC;
15 requester/carry matrix; 16 old requester keys; 17 new requester keys; 18 nO;
19 original requester positions; 20 wanted rows; 21 wanted work; 22 hash work;
23 collision histogram; 24 source/count header;
25 tagged B; 26 tagged C; 27 B weights; 28 C weights;
29 fourth tensor; 30 count output; 31 four-column scratch; 32 four-column powers;
33 potential columns; 34 potential powers;
35 admissibility flags; 36 B scores; 37 C scores; 38 paired scores;
39 new prefix length j+1.
The 106-cell source/count header uses these fixed new-key/wanted-row pointers;
its wanted-count slot104 is set from the actual emitted row cursor. -/
def body : Stmt :=
  .set 40 (v 2 +' k 2) ;;
  .set 41 (v 0 +' v 1 *' v 40) ;;
  .call 6 [v 3,v 4,v 2,v 41] 42 ;;
  .call 14 [v 7,v 41,v 8,v 9,v 10,v 40,v 5,v 6,v 22] 48 ;;
  .call 14 [v 11,v 41,v 12,v 13,v 14,v 40,v 5,v 6,v 22] 48 ;;
  .call 14 [v 15,v 41,v 16,v 17,v 18,v 40,v 5,v 6,v 22] 48 ;;
  .call 19 [v 39,v 17,v 19,v 18,v 20,v 21] 43 ;;
  .call 24 [v 43 -' v 20,k 3] 44 ;;
  .call 20 [v 9,v 10,v 23,v 6 *' v 5] 45 ;;
  .call 20 [v 13,v 14,v 23,v 6 *' v 5] 46 ;;
  .store (v 24 +' k 104) (v 44) ;;
  .call (25+LightWeightedGlobalTensorDriver.entry) [v 24,v 25,v 10,v 26,v 14,v 2,v 27,v 28,v 29,v 44,v 30,
    v 31,v 32,v 33,v 34] 47 ;;
  .store (v 35 +' v 1) (v 42) ;;
  .store (v 36 +' v 1) (v 45) ;;
  .store (v 37 +' v 1) (v 46) ;;
  .store (v 38 +' v 1) (v 47) ;;
  .set 0 (v 42)

def spanAppend : Program := ReportingHostRelocation.program
  LightStoredSpan.program LightTernaryAppendKeys.program

def withWanted (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) : Program :=
  ReportingHostRelocation.program spanAppend
    (LightTernaryWantedBatch.program p R S raws words maps)

def withCollision (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) : Program :=
  ReportingHostRelocation.program (withWanted p R S raws words maps)
    LightOriginalCollisionScore.program

def withDivision (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) : Program :=
  ReportingHostRelocation.program (withCollision p R S raws words maps) LightSmallDivide.program

def libraries (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) : Program :=
  ReportingHostRelocation.program (withDivision p R S raws words maps)
    (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K)

def program (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) : Program :=
  libraries p R S K raws words maps xl yl zl xr yr zr++[body]

def time (TS TB TC TO TW TD XB XC TP : ℕ) : ℕ :=
  TS+TB+TC+TO+TW+TD+XB+XC+TP+1000

@[simp] theorem spanAppend_length : spanAppend.length=15 := rfl
@[simp] theorem wanted_length (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) :
    (LightTernaryWantedBatch.program p R S raws words maps).length=5 := rfl
@[simp] theorem withWanted_length (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) :
    (withWanted p R S raws words maps).length=20 := by
  simp [withWanted,ReportingHostRelocation.program]
@[simp] theorem withCollision_length (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) :
    (withCollision p R S raws words maps).length=24 := by
  simp [withCollision,ReportingHostRelocation.program]
@[simp] theorem withDivision_length (p R S : ℕ) (raws : List ℤ) (words maps : List ℕ) :
    (withDivision p R S raws words maps).length=25 := by
  simp [withDivision,ReportingHostRelocation.program,LightSmallDivide.program]
@[simp] theorem libraries_length (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) :
    (libraries p R S K raws words maps xl yl zl xr yr zr).length=176 := by
  simp [libraries,ReportingHostRelocation.program]
@[simp] theorem program_length (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) :
    (program p R S K raws words maps xl yl zl xr yr zr).length=177 := by simp [program]

def args (menu seed J catalog catalogRows p power Bmatrix Bold Bnew nB
    Cmatrix Cold Cnew nC Omatrix Oold Onew nO positions wanted work hashWork hist
    header leftTagged rightTagged leftWeights rightWeights tensor countOutput quadScratch
    quadPowers potentialColumns potentialPowers flags scoreB scoreC scorePaired prefixLength : ℕ) : List ℤ :=
  [menu,seed,J,catalog,catalogRows,p,power,Bmatrix,Bold,Bnew,nB,Cmatrix,Cold,Cnew,nC,
    Omatrix,Oold,Onew,nO,positions,wanted,work,hashWork,hist,header,leftTagged,rightTagged,
    leftWeights,rightWeights,tensor,countOutput,quadScratch,quadPowers,potentialColumns,
    potentialPowers,flags,scoreB,scoreC,scorePaired,prefixLength]

section Lift
variable {lim : Limits} {entry depth T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
  {Post : ℤ → (ℕ → ℤ) → Prop}

theorem lift_span (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ)
    (h : Meets lim LightStoredSpan.program entry depth vals μ T Post) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) entry depth vals μ T Post := by
  have hh := h.append
    (LightTernaryAppendKeys.program.map (ReportingHostRelocation.relocate 8)++
      (LightTernaryWantedBatch.program p R S raws words maps).map (ReportingHostRelocation.relocate 15)++
      LightOriginalCollisionScore.program.map (ReportingHostRelocation.relocate 20)++
      LightSmallDivide.program.map (ReportingHostRelocation.relocate 24)++
      (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K).map (ReportingHostRelocation.relocate 25)++[body])
  simpa only [program,libraries,withDivision,withCollision,withWanted,spanAppend,
    ReportingHostRelocation.program,LightStoredSpan.program_length,
    LightTernaryAppendKeys.program,LightSignedRowHash.program,
    wanted_length,LightOriginalCollisionScore.program_length,LightSmallDivide.program,
    List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.reduceAdd,
    List.append_assoc] using hh

theorem lift_append (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ)
    (h : Meets lim LightTernaryAppendKeys.program entry depth vals μ T Post) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) (8+entry) depth vals μ T Post := by
  have hh := (ReportingHostRelocation.meets h LightStoredSpan.program).append
    ((LightTernaryWantedBatch.program p R S raws words maps).map (ReportingHostRelocation.relocate 15)++
      LightOriginalCollisionScore.program.map (ReportingHostRelocation.relocate 20)++
      LightSmallDivide.program.map (ReportingHostRelocation.relocate 24)++
      (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K).map (ReportingHostRelocation.relocate 25)++[body])
  simpa only [program,libraries,withDivision,withCollision,withWanted,spanAppend,
    ReportingHostRelocation.program,LightStoredSpan.program_length,
    LightTernaryAppendKeys.program,LightSignedRowHash.program,
    wanted_length,LightOriginalCollisionScore.program_length,LightSmallDivide.program,
    List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.reduceAdd,
    List.append_assoc] using hh

theorem lift_wanted (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ)
    (h : Meets lim (LightTernaryWantedBatch.program p R S raws words maps) entry depth vals μ T Post) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) (15+entry) depth vals μ T Post := by
  have hh := (ReportingHostRelocation.meets h spanAppend).append
    (LightOriginalCollisionScore.program.map (ReportingHostRelocation.relocate 20)++
      LightSmallDivide.program.map (ReportingHostRelocation.relocate 24)++
      (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K).map (ReportingHostRelocation.relocate 25)++[body])
  simpa only [program,libraries,withDivision,withCollision,withWanted,spanAppend_length,
    ReportingHostRelocation.program,wanted_length,LightOriginalCollisionScore.program_length,
    LightSmallDivide.program,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Nat.reduceAdd,List.append_assoc] using hh

theorem lift_collision (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ)
    (h : Meets lim LightOriginalCollisionScore.program entry depth vals μ T Post) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) (20+entry) depth vals μ T Post := by
  have hh := (ReportingHostRelocation.meets h (withWanted p R S raws words maps)).append
    (LightSmallDivide.program.map (ReportingHostRelocation.relocate 24)++
      (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K).map (ReportingHostRelocation.relocate 25)++[body])
  simpa only [program,libraries,withDivision,withCollision,withWanted_length,
    ReportingHostRelocation.program,LightOriginalCollisionScore.program_length,LightSmallDivide.program,
    List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.reduceAdd,List.append_assoc] using hh

theorem lift_divide (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ)
    (h : Meets lim LightSmallDivide.program entry depth vals μ T Post) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) (24+entry) depth vals μ T Post := by
  have hh := (ReportingHostRelocation.meets h (withCollision p R S raws words maps)).append
    ((LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K).map (ReportingHostRelocation.relocate 25)++[body])
  simpa only [program,libraries,withDivision,withCollision_length,
    ReportingHostRelocation.program,LightSmallDivide.program,
    List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.reduceAdd,List.append_assoc] using hh

theorem lift_tensor (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ)
    (h : Meets lim (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K) entry depth vals μ T Post) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) (25+entry) depth vals μ T Post := by
  have hh := (ReportingHostRelocation.meets h (withDivision p R S raws words maps)).append [body]
  simpa only [program,libraries,withDivision_length] using hh
end Lift

def entry : ℕ := 176

/-- The candidate's four scalar outputs are stored only after all its actual
kernels have finished. This makes the score arrays independent of scratch
reuse. The execution receipts below name the included concrete libraries,
including the actual tensor/source/count program; there is no score oracle. -/
theorem program_meets {lim : Limits}
    {menu seed J catalog catalogRows p power Bmatrix Bold Bnew nB Cmatrix Cold Cnew nC
      Omatrix Oold Onew nO positions wanted work hashWork hist header leftTagged rightTagged
      leftWeights rightWeights tensor countOutput quadScratch quadPowers potentialColumns
      potentialPowers flags scoreB scoreC scorePaired prefixLength R S K d
      TS TB TC TO TW TD XB XC TP H : ℕ}
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (μ : ℕ → ℤ) (flag collisionB collisionC paired : ℤ)
    (PB PC PO PW PX PY PZ : (ℕ → ℤ) → Prop)
    (hw : (lim.space : ℤ)≤lim.word) (hLen : J+2≤lim.space)
    (hRow : menu+seed*(J+2)≤lim.space)
    (hMod : power*p≤lim.space) (hHeader : header+104<lim.space)
    (hWanted : wanted+3*H≤lim.space) (hDivWord : ((3*H+5 : ℕ) : ℤ)≤lim.word)
    (hFlagAddr : flags+seed<lim.space) (hBAddr : scoreB+seed<lim.space)
    (hCAddr : scoreC+seed<lim.space) (hPAddr : scorePaired+seed<lim.space)
    (hFlagWord : |flag|≤lim.word) (hBWord : |collisionB|≤lim.word)
    (hCWord : |collisionC|≤lim.word) (hPWord : |paired|≤lim.word)
    (hd : d<lim.depth) (hTD : LightSmallDivide.time (3*H) 3≤TD)
    (hSpan : Meets lim LightStoredSpan.program 6 (d+1)
      [catalog,catalogRows,J,menu+seed*(J+2)] μ TS (fun r ν => r=flag ∧ ν=μ))
    (hB : Meets lim LightTernaryAppendKeys.program 6 (d+1)
      [Bmatrix,menu+seed*(J+2),Bold,Bnew,nB,J+2,p,power,hashWork] μ TB (fun _ ν => PB ν))
    (hC : ∀ ν, PB ν → Meets lim LightTernaryAppendKeys.program 6 (d+1)
      [Cmatrix,menu+seed*(J+2),Cold,Cnew,nC,J+2,p,power,hashWork] ν TC (fun _ ξ => PC ξ))
    (hO : ∀ ν, PC ν → Meets lim LightTernaryAppendKeys.program 6 (d+1)
      [Omatrix,menu+seed*(J+2),Oold,Onew,nO,J+2,p,power,hashWork] ν TO (fun _ ξ => PO ξ))
    (hW : ∀ ν, PO ν → Meets lim (LightTernaryWantedBatch.program p R S raws words maps) 4 (d+1)
      [prefixLength,Onew,positions,nO,wanted,work] ν TW
      (fun r ξ => r=((wanted+3*H : ℕ) : ℤ) ∧ PW ξ))
    (hXB : ∀ ν, PW ν → Meets lim LightOriginalCollisionScore.program 0 (d+1)
      [Bnew,nB,hist,power*p] ν XB (fun r ξ => r=collisionB ∧ PX ξ))
    (hXC : ∀ ν, PX ν → Meets lim LightOriginalCollisionScore.program 0 (d+1)
      [Cnew,nC,hist,power*p] ν XC (fun r ξ => r=collisionC ∧ PY ξ))
    (hTensor : ∀ ν, PY ν →
      Meets lim (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K) LightWeightedGlobalTensorDriver.entry (d+1)
        [header,leftTagged,nB,rightTagged,nC,J,leftWeights,rightWeights,tensor,H,countOutput,
          quadScratch,quadPowers,potentialColumns,potentialPowers]
        (Function.update ν (header+104) (H : ℤ)) TP (fun r ξ => r=paired ∧ PZ ξ)) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) 176 d
      (args menu seed J catalog catalogRows p power Bmatrix Bold Bnew nB Cmatrix Cold Cnew nC
        Omatrix Oold Onew nO positions wanted work hashWork hist header leftTagged rightTagged
        leftWeights rightWeights tensor countOutput quadScratch quadPowers potentialColumns
        potentialPowers flags scoreB scoreC scorePaired prefixLength) μ
      (time TS TB TC TO TW TD XB XC TP)
      (fun r ν => r=flag ∧ ∃ ξ, PZ ξ ∧ ν=
        Function.update (Function.update (Function.update (Function.update ξ
          (flags+seed) flag) (scoreB+seed) collisionB) (scoreC+seed) collisionC)
          (scorePaired+seed) paired) := by
  have hlengthWord : ((J+2 : ℕ) : ℤ)≤lim.word := (Int.ofNat_le.mpr hLen).trans hw
  have hrowWord : ((menu+seed*(J+2) : ℕ) : ℤ)≤lim.word := (Int.ofNat_le.mpr hRow).trans hw
  have hprodWord : ((seed*(J+2) : ℕ) : ℤ)≤lim.word := by omega
  have hprodNonneg : 0≤(seed : ℤ)*((J : ℤ)+2) := by positivity
  have hprodIntWord : (seed : ℤ)*((J : ℤ)+2)≤lim.word := by exact_mod_cast hprodWord
  have hrowIntWord : (menu : ℤ)+(seed : ℤ)*((J : ℤ)+2)≤lim.word := by exact_mod_cast hrowWord
  have hmodWord : ((power*p : ℕ) : ℤ)≤lim.word := (Int.ofNat_le.mpr hMod).trans hw
  have hcountWord : (H : ℤ)≤lim.word := by omega
  have h0 := lift_span p R S K raws words maps xl yl zl xr yr zr hSpan
  have h1 := lift_append p R S K raws words maps xl yl zl xr yr zr hB
  have hmain : (program p R S K raws words maps xl yl zl xr yr zr)[176]?=some body := by
    unfold program
    rw [← libraries_length p R S K raws words maps xl yl zl xr yr zr]
    simp
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (J+2 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (menu+seed*(J+2) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h0) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro rs μs ⟨hrs,hμs⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μs
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h1) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro rb μb hb <;> try with_unfolding_none refine Ends.skip ?_))
  have h2 := lift_append p R S K raws words maps xl yl zl xr yr zr (hC μb hb)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h2 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h2) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro rc μc hc <;> try with_unfolding_none refine Ends.skip ?_))
  have h3 := lift_append p R S K raws words maps xl yl zl xr yr zr (hO μc hc)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h3 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h3) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro ro μo ho <;> try with_unfolding_none refine Ends.skip ?_))
  have h4 := lift_wanted p R S K raws words maps xl yl zl xr yr zr (hW μo ho)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h4 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h4) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro rwanted μw ⟨hrwanted,hwanted⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hdivide := (LightSmallDivide.program_meets (d := d+1) (a := 3*H) (b := 3) μw hDivWord).mono_time hTD
  have hdivide' : Meets lim LightSmallDivide.program 0 (d+1) [((3*H : ℕ) : ℤ),3] μw TD
      (fun r ν => r=(H : ℤ) ∧ ν=μw) := by
    simpa only [Nat.mul_div_right H (by decide : 0<3),Nat.cast_ofNat] using hdivide
  have h5 := lift_divide p R S K raws words maps xl yl zl xr yr zr hdivide'
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h5 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h5) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrwanted] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrwanted] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrwanted] <;> omega)
    on_goal -1 => (rintro rcount μd ⟨hrcount,hμd⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μd
  have h6 := lift_collision p R S K raws words maps xl yl zl xr yr zr (hXB μw hwanted)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h6 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h6) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro xb μxb ⟨hrxb,hxb⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have h7 := lift_collision p R S K raws words maps xl yl zl xr yr zr (hXC μxb hxb)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h7 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h7) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro xc μxc ⟨hrxc,hxc⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (header+104) (H : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrcount] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrcount] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrcount] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have h8 := lift_tensor p R S K raws words maps xl yl zl xr yr zr (hTensor μxc hxc)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h8 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h8) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrcount] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrcount] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrcount] <;> omega)
    on_goal -1 => (rintro xp μxp ⟨hrxp,hxp⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (flags+seed) (flag) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrs] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrs] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrs] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (scoreB+seed) (collisionB) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrxb] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrxb] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrxb] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (scoreC+seed) (collisionC) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrxc] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrxc] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrxc] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (scorePaired+seed) (paired) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrxp] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrxp] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrxp] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (flag) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrs] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrs] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrs] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨by simp [args,setLocal],μxp,hxp,rfl⟩

end ThreeSum.LightWeightedGlobalSeedScore
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


