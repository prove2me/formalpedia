-- Prove2me | Definitions.hex_b5.hex_11.Def_WSubmissionWeightedGlobalTernaryColoredLoopABI
-- name    : WSubmissionWeightedGlobalTernaryColoredLoopABI
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:43:49.601316+00:00
-- url     : https://prove2.me/theorems/b511d171-986b-55aa-9437-6829990269e9
-- title:
--   W module Submission.Weighted.Global.TernaryColoredLoopABI
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_5d.hex_50.Def_WSubmissionWeightedGlobalTernaryArenaLoopState
import Definitions.hex_b1.hex_c9.Def_WSubmissionWeightedGlobalLightTernaryColoredSolver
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
namespace ThreeSum.WeightedGlobalColoredLoopABI
open Light WeightedGlobalArenaLayout WeightedGlobalArenaLoop LightWeightedGlobalColoredSolver WeightedGlobalLocalParameters
variable {p m F K N : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
set_option maxHeartbeats 1500000

theorem values (S : Setup p m F K N E) (loc μ : ℕ→ℤ) (header : ℕ)
    (h5 : loc 5=(header:ℤ)) (h6 : loc 6=(S.input.free:ℤ))
    (h8 : loc 8=(addr S.input.free S.input.capacity 2:ℤ))
    (h9 : loc 9=(addr S.input.free S.input.capacity 3:ℤ))
    (h10 : loc 10=(addr S.input.free S.input.capacity 1:ℤ))
    (h11 : loc 11=(addr S.input.free S.input.capacity 13:ℤ))
    (hR : μ (header+15)=(S.rounds:ℤ)) (hJ : μ (header+16)=(S.arrays.J:ℤ)) :
    (loopArgs m F p (fixedAlpha m 2) (WeightedGlobalArenaSourceSetup.alphaRank m)
      (TernaryCodeSemantics.address S.Q.val) S.wordRadix S.alpha S.beta S.budgetScale).map
        (fun e=>e.val ⟨loc,μ⟩)=S.initArgs := by
  simp only [loopArgs,List.map_cons,List.map_nil,H,M,v,k,Expr.val,Op.eval,h5,h6,h8,h9,h10,h11,
    ←Nat.cast_add,Int.toNat_natCast,hR,hJ,Setup.initArgs,Setup.argv,LightWeightedGlobalPrefixLoop.args]
  simp [addr]

def scalar (S : Setup p m F K N E) : ℕ :=
  m+F+p+fixedAlpha m 2+WeightedGlobalArenaSourceSetup.alphaRank m+TernaryCodeSemantics.address S.Q.val+
    S.wordRadix+S.alpha+S.beta+S.budgetScale+S.arrays.J+S.rounds

theorem safe {lim : Limits} (S : Setup p m F K N E) (loc μ : ℕ→ℤ) (header : ℕ)
    (h5 : loc 5=(header:ℤ)) (hheader : header+17≤lim.space)
    (hw : (lim.space:ℤ)≤lim.word) (hs : (scalar S:ℤ)≤lim.word) :
    ∀e∈loopArgs m F p (fixedAlpha m 2) (WeightedGlobalArenaSourceSetup.alphaRank m)
      (TernaryCodeSemantics.address S.Q.val) S.wordRadix S.alpha S.beta S.budgetScale,
      e.Safe lim ⟨loc,μ⟩ := by
  have hb : ((header+16:ℕ):ℤ)<lim.space := by exact_mod_cast (show header+16<lim.space by omega)
  simp only [scalar,Nat.cast_add] at hs
  intro e he
  simp only [loopArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [H,M,k,v,Expr.Safe,Expr.val,Op.eval,h5,Limits.Addr]
  all_goals try trivial
  all_goals try omega
  all_goals try simp only [Nat.cast_ofNat,abs_of_nonneg (by positivity : (0:ℤ)≤(header:ℤ)+15),
    abs_of_nonneg (by positivity : (0:ℤ)≤(header:ℤ)+16)]
  all_goals repeat' apply And.intro
  all_goals first | trivial | omega

@[simp] theorem cost (m F p alpha2 alphaRank localQ R a b scale : ℕ) :
    ((loopArgs m F p alpha2 alphaRank localQ R a b scale).map Expr.cost).sum=23 := by rfl

end ThreeSum.WeightedGlobalColoredLoopABI
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


