-- Prove2me | Definitions.hex_36.hex_df.Def_WSubmissionWeightedGlobalTernaryColoredSolverNeed
-- name    : WSubmissionWeightedGlobalTernaryColoredSolverNeed
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:53:48.34276+00:00
-- url     : https://prove2.me/theorems/36df5677-3c53-5bcd-831e-d453cf28702b
-- title:
--   W module Submission.Weighted.Global.TernaryColoredSolverNeed
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_cb.hex_41.Def_WSubmissionWeightedGlobalTernaryArenaAllocationResources
import Definitions.hex_36.hex_a2.Def_WSubmissionWeightedGlobalLightTernaryColorPreparationProof
import Definitions.hex_5d.hex_86.Def_WSubmissionThreeSumTernaryColorPreludeResources
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredSolverNeed
open Light WeightedGlobalArenaLayout WeightedGlobalArenaAllocation WeightedGlobalArenaPrefixFootprints
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters LightWeightedGlobalColorPreparation
set_option maxHeartbeats 500000
set_option maxRecDepth 24000
variable {p m F : ℕ} [Fact p.Prime]

/-- Actual worst-case color preparation storage, before the reused arena. -/
def preparationCells (M b n U : ℕ) : ℕ :=
  1000*(n+U+LightWeightedGlobalDimensions.J M b n U+3)^2*
    (2^(LightWeightedGlobalDimensions.J M b n U)+1)

def need {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) (n U : ℕ) : Need :=
  let J := LightWeightedGlobalDimensions.J M b n U
  let a := WeightedGlobalArenaAllocationResources.need Alloc n U
  ⟨LightTernaryColorPrelude.word n U+LightTernarySignedMatrix.word U b J+
    LightTernaryCarryCodes.word J (2^J)+LightWeightedGlobalDimensions.word M b p K n U+a.word+100,
    preparationCells M b n U+a.cells,a.depth+LightTernaryColorPrelude.depth n+1000⟩

theorem space_translate (free n J U : ℕ) :
    LightWeightedGlobalColorPreparationProof.space free n J U=
      free+LightWeightedGlobalColorPreparationProof.space 0 n J U := by
  unfold LightWeightedGlobalColorPreparationProof.space arenaFree work oMatrix positions carry cMatrix bMatrix headerAt
  omega

theorem preparation_space_general (n U J : ℕ) :
    LightWeightedGlobalColorPreparationProof.space 0 n J U≤1000*(n+U+J+3)^2*(2^J+1) := by
  let q := 2^J
  let a := n+U+J+3
  let e := a^2*(q+1)
  have ha : 1≤a := by dsimp [a]; omega
  have hs : a≤a^2 := by nlinarith
  have he : a^2≤e := Nat.le_mul_of_pos_right _ (by dsimp [q]; positivity)
  have hle (x : ℕ) (h : x≤a) : x≤e := h.trans (hs.trans he)
  have hn : n≤a := by dsimp [a]; omega
  have hU : U≤a := by dsimp [a]; omega
  have hJ : J+2≤a := by dsimp [a]; omega
  have hwidth : LightColorParametersCosts.width n≤a :=
    (TernaryColorPreludeResources.width_le n).trans (by dsimp [a]; omega)
  have hq : q≤e := (Nat.le_mul_of_pos_left (q+1) (by nlinarith : 0<a^2)).trans' (by omega)
  have hprod : n*(J+2)≤e := (Nat.mul_le_mul hn hJ).trans (by simpa [pow_two] using he)
  have hqp : q*(J+1)≤e := by
    have hh := Nat.mul_le_mul (show q≤q+1 by omega) ((show J+1≤a by omega).trans hs)
    simpa [e,Nat.mul_comm] using hh
  have hnq : n*q≤e := by
    have hh := Nat.mul_le_mul (hn.trans hs) (show q≤q+1 by omega)
    exact hh
  have hnqp : n*q*(J+2)≤e := by
    have hh := Nat.mul_le_mul_right (q+1) (Nat.mul_le_mul hn hJ)
    have hh' := Nat.mul_le_mul_right (n*(J+2)) (show q≤q+1 by omega)
    calc
      _=n*(J+2)*q := by ring
      _≤n*(J+2)*(q+1) := by simpa only [Nat.mul_comm] using hh'
      _≤e := by simpa [e,pow_two] using hh
  have hne := hle n hn
  have hue := hle U hU
  have hje := hle J (by omega)
  have hwe := hle (LightColorParametersCosts.width n) hwidth
  have hone := hle 1 ha
  change _≤1000*a^2*(q+1)
  rw [Nat.mul_assoc]
  change _≤1000*e
  unfold LightWeightedGlobalColorPreparationProof.space arenaFree work oMatrix positions carry cMatrix bMatrix headerAt
  change _≤1000*e
  dsimp only [q] at hprod hqp hnq hnqp
  nlinarith only [hprod,hqp,hnq,hnqp,hne,hue,hje,hwe,hone,hq]

theorem preparation_space (M b n U : ℕ) :
    LightWeightedGlobalColorPreparationProof.space 0 n (LightWeightedGlobalDimensions.J M b n U) U≤
      preparationCells M b n U := preparation_space_general n U _

theorem poly_of_uniform (M : ℕ) (f : ℕ→ℕ→Need)
    (h : Uniform M (fun n U _=>(f n U).word+(f n U).cells+(f n U).depth)) : PolyNeed f := by
  unfold Uniform at h
  obtain ⟨D,E,h⟩ := h
  refine ⟨Nat.size D,E,fun n U=>?_⟩
  have hd := (Nat.lt_size_self D).le
  have hp := Nat.pow_le_pow_left (show n+U+1≤(n+1)*(U+1) by nlinarith) E
  have hh := (h n U 0 (Nat.zero_le _)).trans (Nat.mul_le_mul hd hp)
  have hpoly : polyBound (Nat.size D) E [n,U]=2^(Nat.size D)*((n+1)*(U+1))^E := by
    simp [polyBound]
  rw [←hpoly] at hh
  dsimp only at hh
  exact ⟨by omega,by omega,by omega⟩

theorem polyNeed {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) (hM : 1<M) (hb : 1<b) :
    PolyNeed (need Alloc) := by
  have hn := inputN M
  have hU := inputU M
  have hJ := digits hM hb
  have hq := carries hM hb
  have hc : Uniform M (fun n U _=>capacity Alloc.D Alloc.E (n+U)) := by
    dsimp only [capacity]
    exact Uniform.mul (Uniform.const M (256 * (Alloc.D + 1))) (Uniform.pow (Uniform.add (Uniform.add hn hU) (Uniform.const M 1)) Alloc.E)
  have hprep : Uniform M (fun n U _=>preparationCells M b n U) := by
    dsimp only [preparationCells]
    exact Uniform.mul (Uniform.mul (Uniform.const M 1000) (Uniform.pow (Uniform.add (Uniform.add (Uniform.add hn hU) hJ) (Uniform.const M 3)) 2)) (Uniform.add hq (Uniform.const M 1))
  have hcol : Uniform M (fun n U _=>LightTernaryColorPrelude.word n U) := by
    refine (((Uniform.const M 1000).mul (hn.succ)).mul (hU.succ)).mono ?_
    intro n U j hj
    exact TernaryColorPreludeResources.word_bound n U
  have hmat : Uniform M (fun n U _=>LightTernarySignedMatrix.word U b (LightWeightedGlobalDimensions.J M b n U)) := by
    dsimp only [LightTernarySignedMatrix.word,LightTernarySignedRow.word,LightOutputDecodeDigits.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M 4) (Uniform.mul (Uniform.const M 3) hU)) (Uniform.const M (4 * b))) (Uniform.mul (Uniform.const M 4) hJ)) (Uniform.const M 32)
  have hcarry : Uniform M (fun n U _=>LightTernaryCarryCodes.word (LightWeightedGlobalDimensions.J M b n U)
      (2^(LightWeightedGlobalDimensions.J M b n U))) := by
    dsimp only [LightTernaryCarryCodes.word,LightOutputDecodeDigits.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M 4) hq) (Uniform.const M (4 * 2))) (Uniform.mul (Uniform.const M 4) hJ)) (Uniform.const M 32)) (Uniform.const M 100)
  have hdim : Uniform M (fun n U _=>LightWeightedGlobalDimensions.word M b p K n U) := by
    have hh : Uniform M (fun n U _=>LightWeightedGlobalDimensions.coefficient M b p K*(n+1)^2*(U+1)) := by exact Uniform.mul (Uniform.mul (Uniform.const M (LightWeightedGlobalDimensions.coefficient M b p K)) (Uniform.pow (Uniform.add hn (Uniform.const M 1)) 2)) (Uniform.add hU (Uniform.const M 1))
    apply hh.mono
    intro n U j hj
    exact LightWeightedGlobalDimensions.word_polynomial hM hb n U
  have hdepth : Uniform M (fun n _ _=>LightTernaryColorPrelude.depth n) := by
    refine (((Uniform.const M 3).mul hn).add (Uniform.const M 20)).mono ?_
    intro n U j hj
    have hd := TernaryColorPreludeResources.depth_bound n
    have hw := TernaryColorPreludeResources.width_le n
    omega
  apply poly_of_uniform M
  dsimp only [need,WeightedGlobalArenaAllocationResources.need]
  exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add hcol hmat) hcarry) hdim) (Uniform.mul (Uniform.const M 1000) hc)) (Uniform.const M 100)) (Uniform.add hprep (Uniform.mul (Uniform.const M slots) hc))) (Uniform.add (Uniform.add (Uniform.add hc (Uniform.const M 200)) hdepth) (Uniform.const M 1000))

theorem preparation_bounds {maps : Fin F→Weight m p} {τ cap M b K H drift scale n U free d : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) {lim : Limits}
    (h : (need Alloc n U).Ok lim free d) :
    LightWeightedGlobalColorPreparationProof.Bounds lim b n U (LightWeightedGlobalDimensions.J M b n U) (d+1) := by
  have hw := h.word
  have hd := h.depth
  dsimp only [need] at hw hd
  refine ⟨h.space,?_,?_,?_,by omega,by omega⟩
  all_goals apply (fun x (hx : x≤(need Alloc n U).word)=> (Int.ofNat_le.mpr hx).trans h.word)
  all_goals dsimp only [need]
  all_goals omega

 theorem preparation_fits {maps : Fin F→Weight m p} {τ cap M b K H drift scale n U free d : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) {lim : Limits}
    (h : (need Alloc n U).Ok lim free d) :
    LightWeightedGlobalColorPreparationProof.space free n (LightWeightedGlobalDimensions.J M b n U) U≤lim.space := by
  have hh := preparation_space M b n U
  rw [space_translate]
  have hc := h.cells
  dsimp only [need] at hc
  omega

theorem arena_ok {maps : Fin F→Weight m p} {τ cap M b K H drift scale n U free d a bN c : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) {lim : Limits}
    (h : (need Alloc n U).Ok lim free d) (ha : a≤n) (hb : bN≤n) (hc : c≤n) :
    (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim
      (arenaFree free n (LightColorParametersCosts.width n) a bN c (LightWeightedGlobalDimensions.J M b n U) U) (d+100) := by
  have hm := LightWeightedGlobalColorPreparationProof.arenaFree_mono free n (LightColorParametersCosts.width n)
    (LightWeightedGlobalDimensions.J M b n U) U a bN c ha hb hc
  have hp := preparation_space M b n U
  have hactual : arenaFree free n (LightColorParametersCosts.width n) a bN c
      (LightWeightedGlobalDimensions.J M b n U) U≤free+preparationCells M b n U := by
    calc
      _≤LightWeightedGlobalColorPreparationProof.space free n (LightWeightedGlobalDimensions.J M b n U) U := hm
      _=free+LightWeightedGlobalColorPreparationProof.space 0 n (LightWeightedGlobalDimensions.J M b n U) U := space_translate _ _ _ _
      _≤_ := Nat.add_le_add_left hp free
  apply h.mono
  · dsimp only [need]
    omega
  · dsimp only [need]
    change _≤free+(preparationCells M b n U+_)
    omega
  · dsimp only [need]
    omega

theorem dimension_words {maps : Fin F→Weight m p} {τ cap M b K H drift scale n U free d : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) {lim : Limits}
    (h : (need Alloc n U).Ok lim free d) :
    (LightWeightedGlobalDimensions.r M n:ℤ)≤lim.word ∧
    (LightWeightedGlobalDimensions.J M b n U:ℤ)≤lim.word ∧
    (LightWeightedGlobalDimensions.dim M b p K n U:ℤ)≤lim.word ∧
    ((p^(LightWeightedGlobalDimensions.dim M b p K n U):ℕ):ℤ)≤lim.word := by
  have hw : (LightWeightedGlobalDimensions.word M b p K n U:ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (show LightWeightedGlobalDimensions.word M b p K n U≤(need Alloc n U).word by
      dsimp only [need];omega)).trans h.word
  have hs (v : ℕ) (hv : v≤LightWeightedGlobalDimensions.word M b p K n U) : (v:ℤ)≤lim.word :=
    (Int.ofNat_le.mpr hv).trans hw
  refine ⟨hs _ ?_,hs _ ?_,hs _ ?_,hs _ ?_⟩
  all_goals unfold LightWeightedGlobalDimensions.word;omega

theorem initialization_constants {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) (n U : ℕ) :
    p+4^(fixedLength m)+F≤capacity Alloc.D Alloc.E (n+U) := by
  have hf := (Alloc.fits n U 0 (Nat.zero_le _)).sourceWord
  dsimp only [numbers] at hf
  omega

theorem initial_word {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) (n U nO : ℕ)
    (hnO : nO≤n*2^(LightWeightedGlobalDimensions.J M b n U)) :
    LightTernaryInitialBudgets.word K b (p^(2*K)) drift scale n
      (LightWeightedGlobalDimensions.J M b n U) nO≤capacity Alloc.D Alloc.E (n+U) := by
  have hf := (Alloc.fits n U 0 (Nat.zero_le _)).budgets
  have hm : LightTernaryInitialBudgets.word K b (p^(2*K)) drift scale n
      (LightWeightedGlobalDimensions.J M b n U) nO≤
    LightTernaryInitialBudgets.word K b (p^(2*K)) drift scale n
      (LightWeightedGlobalDimensions.J M b n U) (n*2^(LightWeightedGlobalDimensions.J M b n U)) := by
    unfold LightTernaryInitialBudgets.word LightTernaryInitialBudgets.initial
    gcongr
  change _+_*LightTernaryInitialBudgets.word K b (p^(2*K)) drift scale n
    (LightWeightedGlobalDimensions.J M b n U) (n*2^(LightWeightedGlobalDimensions.J M b n U))+_≤_ at hf
  simp only [pow_zero,one_mul] at hf
  omega

/-- The global prelude' computes n^κ literally, so this substitution is
fixed in the final per-color need and remains polynomial. -/
def fixedNeed {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) (κ n _U : ℕ) : Need :=need Alloc n (n^κ)

 theorem polyNeed_power {f : ℕ→ℕ→Need} (hf : PolyNeed f) (κ : ℕ) :
    PolyNeed (fun n _U=>f n (n^κ)) := by
  obtain ⟨s,k,h⟩ := hf
  let E := (κ+1)*k
  refine ⟨s+k,E,fun n U=>?_⟩
  have hpow : n^κ≤(n+1)^κ := Nat.pow_le_pow_left (by omega) _
  have hone : 1≤(n+1)^κ := Nat.one_le_pow _ _ (by omega)
  have hb : (n+1)*(n^κ+1)≤2*(n+1)^(κ+1) := by
    have hh := Nat.mul_le_mul_left (n+1) (show n^κ+1≤2*(n+1)^κ by omega)
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  have hm : polyBound s k [n,n^κ]≤polyBound (s+k) E [n,U] := by
    simp only [polyBound,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
    calc
      _≤2^s*(2*(n+1)^(κ+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _=2^(s+k)*(n+1)^E := by simp only [E,mul_pow,←pow_mul,pow_add]; ring
      _≤_ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) E)
  exact ⟨(h n (n^κ)).1.trans hm,(h n (n^κ)).2.1.trans hm,(h n (n^κ)).2.2.trans hm⟩

theorem fixed_polyNeed {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) (hM : 1<M) (hb : 1<b) (κ : ℕ) :
    PolyNeed (fixedNeed Alloc κ) := polyNeed_power (polyNeed Alloc hM hb) κ

end ThreeSum.WeightedGlobalColoredSolverNeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


