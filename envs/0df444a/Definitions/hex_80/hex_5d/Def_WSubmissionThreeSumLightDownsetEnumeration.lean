-- Prove2me | Definitions.hex_80.hex_5d.Def_WSubmissionThreeSumLightDownsetEnumeration
-- name    : WSubmissionThreeSumLightDownsetEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:04:28.01377+00:00
-- url     : https://prove2.me/theorems/805d44c9-a96e-54dd-b807-f7423f221022
-- title:
--   W module Submission.ThreeSum.LightDownsetEnumeration
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f6.hex_fc.Def_WSubmissionThreeSumLightSubsetEnumerationSetup
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Sequential enumeration of a compact downset

This routine invokes the guarded layer enumerator for the successive
cardinalities. Each layer starts immediately after the preceding layer;
the only traversal besides the emitted masks is polynomial in the bit
width. All power-table reads are shared across the layer calls.
-/

namespace ThreeSum.LightDownsetEnumeration

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def layers (L : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => layers L j ++ enumerateLayer L j

theorem layers_length (L j : ℕ) : (layers L j).length = layerOffset L j := by
  induction j with
  | zero => simp [layers]
  | succ j ih =>
    simp only [layers,List.length_append,ih,enumerateLayer_length,layerOffset_succ]

theorem layers_eq_through (L j : ℕ) : layers L (j+1) = enumerateThrough L j := by
  induction j with
  | zero => simp [layers,enumerateThrough]
  | succ j ih =>
    change layers L (j+1) ++ enumerateLayer L (j+1) = _
    rw [ih]
    rfl

theorem layers_eq_downset {L cut : ℕ} (hcut : cut ≤ L) :
    layers L (cut+1) = enumerateDownset L cut := by
  simp only [enumerateDownset,Nat.min_eq_left hcut,layers_eq_through]

def budget (L cut : ℕ) : ℕ := 150*((4*L+1)*downsetCap L cut+1)

theorem layer_time_le_budget {L cut j : ℕ} (hcut : cut ≤ L) (hj : j ≤ cut) :
    LightSubsetEnumeration.time L j ≤ budget L cut := by
  have ho := layerOffset_mono L (show j+1 ≤ cut+1 by omega)
  rw [layerOffset_succ] at ho
  have hcap : layerOffset L (cut+1) = downsetCap L cut := by
    simp [downsetCap,Nat.min_eq_left hcut]
  have hc : L.choose j ≤ downsetCap L cut := by omega
  have h := LightSubsetEnumeration.time_bound L j
  exact h.trans (Nat.mul_le_mul_left 150
    (Nat.add_le_add_right (Nat.mul_le_mul_left (4*L+1) hc) 1))

def roundBody (pEnum : ℕ) : Stmt :=
  .call pEnum [v 0,v 4,k 0,v 2 +' v 5,v 3] 6 ;;
  .set 5 (v 5 +' v 6)

def body (pEnum : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 4 (v 1 +' k 1) (roundBody pEnum) ;;
  .set 0 (v 5)

def time (L cut : ℕ) : ℕ := (cut+1)*(budget L cut+70)+40

def Inv (μ : ℕ → ℤ) (L cut dst powers j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,cut,dst,powers,j,layerOffset L j,r],μ'⟩ ∧
    SegN μ' dst (layers L j) ∧ SameOutside μ μ' dst (layerOffset L j)

theorem meets {pMain pEnum L cut dst powers d : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some (body pEnum))
    (henum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ powers)
    (hpowers : Powers μ powers L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,dst,powers] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧
        SameOutside μ μ' dst (downsetCap L cut)) := by
  have hcap : layerOffset L (cut+1) = downsetCap L cut := by
    simp [downsetCap,Nat.min_eq_left hcut]
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, budget] <;> first | omega | (ring_nf; omega)) | omega | (simp [budget] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, budget] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := (cut+1)*(budget L cut+70)+20)
    (Q := Inv μ L cut dst powers (cut+1))
    (Inv μ L cut dst powers) (cut+1) (budget L cut+50)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal,layerOffset_zero]
      exact (frame_append_zeros [(L : ℤ),cut,dst,powers,0,0] 1).symm
    · exact Seg.nil
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hseg,hsame⟩
    have hjcut : j ≤ cut := by omega
    have hpart := layerOffset_mono L (show j+1 ≤ cut+1 by omega)
    rw [layerOffset_succ,hcap] at hpart
    have hpartial : dst+layerOffset L j ≤ powers := by omega
    have hnext : dst+layerOffset L j+L.choose j ≤ powers := by omega
    have hpowers' : Powers μ' powers L := by
      intro i hi
      rw [hsame (powers+i) (Or.inr (by omega))]
      exact hpowers i hi
    have hcall := (LightSubsetEnumeration.meets henum hw hspace hword
      L j 0 (dst+layerOffset L j) μ' le_rfl (by omega) (by simp) hnext hpowers'
      (d+1) (by omega)).mono_time (layer_time_le_budget hcut hjcut)
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, budget] <;> first | omega | (ring_nf; omega)) | omega | (simp [budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, budget] <;> omega)
      on_goal -1 => (rintro n μ₁ ⟨hn,hnew,hsame₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hnewN : SegN μ₁ (dst+layerOffset L j) (enumerateLayer L j) := by
      simpa [LightSubsetEnumeration.output] using hnew
    have hseg' : SegN μ₁ dst (layers L j) :=
      hseg.of_sameOutside hsame₁ (Or.inl (by rw [layers_length]))
    have hsum : layerOffset L j+L.choose j ≤ lim.space := by omega
    have hsumZ : (layerOffset L j : ℤ)+(L.choose j : ℤ) ≤ lim.word := by
      have hb : (layerOffset L j : ℤ)+(L.choose j : ℤ) ≤ (lim.space : ℤ) := by
        exact_mod_cast hsum
      exact hb.trans hw
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (layerOffset L (j+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn,layerOffset_succ,budget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hn,layerOffset_succ,budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hn,layerOffset_succ,budget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,n,μ₁,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · change Seg μ₁ dst (((layers L j) ++ enumerateLayer L j).map _)
      rw [List.map_append,seg_append,List.length_map,layers_length]
      exact ⟨hseg',hnewN⟩
    · exact hsame.then hsame₁ (fun a ha => by
        rw [layerOffset_succ] at ha
        constructor <;> omega)
  case done =>
    intro σ _ hI
    exact hI
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_,_⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,μ',rfl,hseg,hsame⟩
    have hcZ : (downsetCap L cut : ℤ) ≤ lim.word := by
      have hb : (downsetCap L cut : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show downsetCap L cut ≤ lim.space by omega)
      exact hb.trans hw
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (downsetCap L cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcap] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcap] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hcap] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp, by simpa only [layers_eq_downset hcut] using hseg,
      by simpa only [hcap] using hsame⟩

theorem time_bound {L cut : ℕ} (hcut : cut ≤ L) :
    time L cut ≤ 1000*(L+1)^2*(downsetCap L cut+1) := by
  have hb : budget L cut+70 ≤ 800*(L+1)*(downsetCap L cut+1) := by
    unfold budget
    nlinarith
  have hm := Nat.mul_le_mul_left (cut+1) hb
  have hc := Nat.mul_le_mul_right (800*(L+1)*(downsetCap L cut+1))
    (Nat.succ_le_succ hcut)
  have hp : 1 ≤ (L+1)^2*(downsetCap L cut+1) :=
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  unfold time
  calc
    _ ≤ (L+1)*(800*(L+1)*(downsetCap L cut+1))+40 := Nat.add_le_add_right (hm.trans hc) 40
    _ = 800*((L+1)^2*(downsetCap L cut+1))+40 := by ring
    _ ≤ 1000*((L+1)^2*(downsetCap L cut+1)) := by omega
    _ = _ := by ring

def program : Program := [body 1,LightSubsetEnumeration.body 1]

theorem program_meets {L cut dst powers d : ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ powers)
    (hpowers : Powers μ powers L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,dst,powers] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧
        SameOutside μ μ' dst (downsetCap L cut)) :=
  meets rfl rfl hw hspace hword hcut hdst hpowers hd

end ThreeSum.LightDownsetEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


