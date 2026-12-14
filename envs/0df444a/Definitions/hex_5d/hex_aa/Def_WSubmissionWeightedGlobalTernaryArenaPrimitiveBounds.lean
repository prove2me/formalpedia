-- Prove2me | Definitions.hex_5d.hex_aa.Def_WSubmissionWeightedGlobalTernaryArenaPrimitiveBounds
-- name    : WSubmissionWeightedGlobalTernaryArenaPrimitiveBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:33:08.431583+00:00
-- url     : https://prove2.me/theorems/5daa98db-4409-5091-ab09-b30535bd1fd6
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPrimitiveBounds
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_cf.hex_a3.Def_WSubmissionWeightedGlobalTernaryArenaSourceBounds
import Definitions.hex_55.hex_3c.Def_WSubmissionWeightedGlobalTernaryArenaSeedPrimitiveGuards
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrimitiveBounds
open WeightedGlobalArenaPrefixFootprints WeightedGlobalArenaSourceSetup WeightedGlobalArenaSourceBounds
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
open WeightedGlobalArenaSeedCandidate LightWeightedGlobalSeedScoreFactory
set_option maxHeartbeats 6000000
variable {p m F r : ℕ} [Fact p.Prime]

theorem append_mono {len p b power power' : ℕ} (hb : b≤p) (hp : power≤power') :
    LightTernaryAppendKeys.word len p b power≤LightTernaryAppendKeys.word len p p power' := by
  unfold LightTernaryAppendKeys.word LightSignedRowHash.word
  gcongr

theorem word_bound (maps : Fin F→Weight m p) (τ cap M b K H drift scale : ℕ)
    (I : Input) (A : Inputs) (seed positionCap n U : ℕ)
    (D : Data (config p r I A seed))
    (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n) (hpos : positionCap≤n)
    (hB : D.bB<p) (hC : D.bC<p) (hO : D.bO<p) :
    WeightedGlobalArenaSeedPrimitiveGuards.word maps τ I A seed positionCap D≤
      (numbers maps τ cap M b K H drift scale n U r).sourceWord := by
  have hpp : p^(r-1)≤p^r := Nat.pow_le_pow_right (Fact.out : p.Prime).one_lt.le (by omega)
  have hwB := append_mono (len := A.J+2) hB.le hpp
  have hwC := append_mono (len := A.J+2) hC.le hpp
  have hwO := append_mono (len := A.J+2) hO.le hpp
  have hnBB := Nat.mul_le_mul hnB hnB
  have hnCC := Nat.mul_le_mul hnC hnC
  have hmod := Nat.mul_le_mul_right p hpp
  have hraw : (WeightedGlobalGoodOutputCatalog.raws maps τ).length≤wantedWidth maps τ := by
    unfold wantedWidth; omega
  unfold WeightedGlobalArenaSeedPrimitiveGuards.word WeightedGlobalArenaSeedPrimitiveGuards.rawCap
  rw [hJ] at hwB hwC hwO ⊢
  dsimp only [numbers]
  have ha : 0≤LightTernaryAppendKeys.word (LightWeightedGlobalDimensions.J M b n U+2) p p (p^r) := Nat.zero_le _
  have hRcast : (0 : ℤ)≤(((4^fixedLength m : ℕ) : ℤ)) := by positivity
  omega


theorem spatial (maps : Fin F→Weight m p) (τ cap M b K H drift scale : ℕ)
    (I : Input) (A : Inputs) (n U : ℕ)
    (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r)) :
    I.nB≤I.capacity ∧ I.nC≤I.capacity ∧ I.requesterCount≤I.capacity ∧
    A.J+2≤I.capacity ∧ A.J*p^(r-1)≤I.capacity ∧ p^(r-1)*p≤I.capacity ∧
    3*I.requesterCount*(F*WeightedGlobalGoodOutputCatalog.cap m p τ)^r≤I.capacity ∧
    Nat.log 2 (2*WeightedGlobalArenaSeedPrimitiveGuards.rawCap m p r+1)+2≤I.capacity := by
  have hdepth := HC.depth
  have hsource := HC.sourceWord
  have hspan := HC.spanCells
  have htensor := HC.tensorCells
  have hmatrix := HC.originalMatrixCells
  have hpp : p^(r-1)≤p^r := Nat.pow_le_pow_right (Fact.out : p.Prime).one_lt.le (by omega)
  have hmod := Nat.mul_le_mul_right p hpp
  have hsp := Nat.mul_le_mul_left A.J hpp
  have hwant : F*WeightedGlobalGoodOutputCatalog.cap m p τ≤wantedWidth maps τ := by
    unfold wantedWidth; omega
  have hwpow := Nat.pow_le_pow_left hwant r
  have hcount := Nat.mul_le_mul hO hwpow
  have hΛ : 3≤(LightWeightedGlobalDimensions.J M b n U+2)^4 := by
    have hh := Nat.pow_le_pow_left (show 2≤LightWeightedGlobalDimensions.J M b n U+2 by omega) 4
    norm_num at hh
    omega
  have hfull := Nat.mul_le_mul hcount hΛ
  have htargets : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U)*
      (LightWeightedGlobalDimensions.J M b n U+2) := hO.trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have hlog := Nat.log_le_self 2 (2*(p*(p+1)^r)+1)
  have hRcast : (0 : ℤ)≤(((4^fixedLength m : ℕ) : ℤ)) := by positivity
  dsimp only [numbers] at hdepth hsource hspan htensor hmatrix
  rw [hJ] at hsp ⊢
  have hspComm := hsp.trans_eq (Nat.mul_comm _ _)
  unfold WeightedGlobalArenaSeedPrimitiveGuards.rawCap
  have hfull' : 3*I.requesterCount*(F*WeightedGlobalGoodOutputCatalog.cap m p τ)^r≤
      n*2^(LightWeightedGlobalDimensions.J M b n U)*(wantedWidth maps τ)^r*
        (LightWeightedGlobalDimensions.J M b n U+2)^4 := by nlinarith only [hfull]
  repeat' apply And.intro
  all_goals omega

end ThreeSum.WeightedGlobalArenaPrimitiveBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


