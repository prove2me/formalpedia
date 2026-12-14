-- Prove2me | Definitions.hex_e6.hex_c5.Def_WSubmissionWeightedGlobalTernaryArenaSelectorAllocation
-- name    : WSubmissionWeightedGlobalTernaryArenaSelectorAllocation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:44:35.642519+00:00
-- url     : https://prove2.me/theorems/e6c5b72f-5791-5024-8722-caea1d7ec82c
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSelectorAllocation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_63.hex_f2.Def_WSubmissionWeightedGlobalTernaryArenaCandidateScoreBounds
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaSelectorAllocation
open Light WeightedGlobalArenaPrefixFootprints WeightedGlobalArenaAllocation WeightedGlobalArenaLayout
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters
variable {p m F : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000

/-- The arena's fourth-power envelope pays the selector's genuine integer
cross products without replacing the score cap by the allocation size. -/
theorem word_envelope {T n score dB dC dP tB tC tP : ℕ}
    (hT : 1≤T) (hn : n≤T) (hs : score≤T)
    (hdB : dB≤T) (hdC : dC≤T) (hdP : dP≤T)
    (htB : tB≤T) (htC : tC≤T) (htP : tP≤T) :
    LightTernaryRowSelector.word n score dB dC dP tB tC tP≤(T+1)^4 := by
  have hm : score*(dB+dC+dP+1)≤T*(3*T+1) :=
    Nat.mul_le_mul hs (by omega)
  have h3 : T≤T^3 := by
    calc
      T≤T*T^2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      _=T^3 := by ring
  have h4 : 1≤T^4 := Nat.one_le_pow 4 T hT
  unfold LightTernaryRowSelector.word
  nlinarith

theorem self_fits (A : Numbers) : Fits A.list.sum A := by
  intro v hv
  exact List.le_sum_of_mem hv

/-- Runtime thresholds use the actual requester count. The larger monotone
initial-word expression in the fixed footprint bounds this value. -/
theorem initial_le {K b n J nO nO' : ℕ} (hO : nO≤nO') (a drift scale : ℕ) :
    LightTernaryInitialBudgets.initial K b n J nO≤
      LightTernaryInitialBudgets.word K b a drift scale n J nO' := by
  have hh : LightTernaryInitialBudgets.initial K b n J nO≤
      LightTernaryInitialBudgets.initial K b n J nO' := by
    unfold LightTernaryInitialBudgets.initial
    gcongr
  apply hh.trans
  unfold LightTernaryInitialBudgets.word
  omega

theorem controls (maps : Fin F→Weight m p) (τ cap M b K H drift scale n U j nO : ℕ)
    (hO : nO≤n*2^(LightWeightedGlobalDimensions.J M b n U)) :
    let T := total maps τ cap M b K H drift scale n U j
    1≤T ∧ p^j≤T ∧ (p^(2*K))^j≤T ∧ 9^j*n^2≤T ∧
    (drift*scale)^j*LightTernaryInitialBudgets.initial K b n
      (LightWeightedGlobalDimensions.J M b n U) nO≤T ∧
    (numbers maps τ cap M b K H drift scale n U j).candidateScore≤T ∧
    (p^(LightWeightedGlobalDimensions.dim M b p K n U))^2≤T := by
  let A := numbers maps τ cap M b K H drift scale n U j
  have HF : Fits (total maps τ cap M b K H drift scale n U j) A := self_fits A
  have hlocal := HF.localSize
  have hsource := HF.sourceWord
  have hbudget := HF.budgets
  have hscore := HF.candidateScore
  have hmenu := HF.menuCells
  have hi := initial_le (K := K) (b := b) (n := n)
    (J := LightWeightedGlobalDimensions.J M b n U) hO (p^(2*K)) drift scale
  have hmul := Nat.mul_le_mul_left ((drift*scale)^j) hi
  have hq := TernaryExtensionEncoding.menu_field_upper (p := p)
    (LightWeightedGlobalDimensions.J M b n U+2) K
  have hq' : p^(LightWeightedGlobalDimensions.dim M b p K n U)≤
      8*p^(4*K+1)*(LightWeightedGlobalDimensions.J M b n U+3) := by
    simpa only [LightWeightedGlobalDimensions.dim,show LightWeightedGlobalDimensions.J M b n U+2+1=
      LightWeightedGlobalDimensions.J M b n U+3 by omega] using hq
  have hq2 := Nat.pow_le_pow_left hq' 2
  have hq3 : (8*p^(4*K+1)*(LightWeightedGlobalDimensions.J M b n U+3))^2≤
      (8*p^(4*K+1)*(LightWeightedGlobalDimensions.J M b n U+3))^2*
        (LightWeightedGlobalDimensions.J M b n U+2) := Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [A,numbers] at hlocal hsource hbudget hmenu
  have hRcast : (0 : ℤ)≤(((4 : ℕ) : ℤ)^fixedLength m) := by positivity
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,hscore,?_⟩
  all_goals omega

/-- Every actual selector input is covered by the single fixed arena need. -/
theorem selector {lim : Limits} {depth : ℕ}
    (maps : Fin F→Weight m p) (τ cap M b K H drift scale : ℕ)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (n U j nO free : ℕ) (hj : j≤Nat.clog M (n^2))
    (hO : nO≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim free depth) :
    (LightTernaryRowSelector.word
      ((p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
      ((numbers maps τ cap M b K H drift scale n U j).candidateScore)
      (p^j) (p^j) ((p^(2*K))^j)
      (9^j*n^2) (9^j*n^2)
      ((drift*scale)^j*LightTernaryInitialBudgets.initial K b n
        (LightWeightedGlobalDimensions.J M b n U) nO) : ℤ)≤lim.word := by
  obtain ⟨hT,hd,hp,ht,hinit,hscore,hmenu⟩ := controls maps τ cap M b K H drift scale n U j nO hO
  have hh := word_envelope hT hmenu hscore hd hd hp ht ht hinit
  have he := Alloc.bound n U j hj
  have hc : LightTernaryRowSelector.word
      ((p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
      ((numbers maps τ cap M b K H drift scale n U j).candidateScore)
      (p^j) (p^j) ((p^(2*K))^j) (9^j*n^2) (9^j*n^2)
      ((drift*scale)^j*LightTernaryInitialBudgets.initial K b n
        (LightWeightedGlobalDimensions.J M b n U) nO)≤capacity Alloc.D Alloc.E (n+U) :=
    hh.trans he
  exact (Int.ofNat_le.mpr hc).trans (WeightedGlobalArenaAllocationResources.ok Alloc hok).2.1

end ThreeSum.WeightedGlobalArenaSelectorAllocation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


