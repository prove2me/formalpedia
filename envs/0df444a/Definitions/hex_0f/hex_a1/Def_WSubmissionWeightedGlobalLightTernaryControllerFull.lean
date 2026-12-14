-- Prove2me | Definitions.hex_0f.hex_a1.Def_WSubmissionWeightedGlobalLightTernaryControllerFull
-- name    : WSubmissionWeightedGlobalLightTernaryControllerFull
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:46:13.185184+00:00
-- url     : https://prove2.me/theorems/0fa1c714-852b-5041-bc73-e385a573f806
-- title:
--   W module Submission.Weighted.Global.LightTernaryControllerFull
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_ba.hex_f6.Def_WSubmissionWeightedGlobalLightTernarySeedScoreFull
import Definitions.hex_58.hex_26.Def_WSubmissionWeightedGlobalLightTernaryControllerFactory
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalControllerFactory
open Light LightWeightedGlobalSeedScoreFactory
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

structure Candidate.FullGuard {C : Config} [Fact C.p.Prime] (D : Candidate C) (lim : Limits)
    (depth K R S : ℕ) (raws : List ℤ) (words maps : List ℕ) (μ : ℕ→ℤ) : Prop where
  toGuard : D.Guard lim depth K R S raws words maps μ
  retain : C.wanted+(D.data.wantedRows R S raws words maps).length≤C.tensor
  locations : ∀x∈[C.flags+C.seed,C.scoreB+C.seed,C.scoreC+C.seed,C.scorePaired+C.seed],
    x<C.Bnew ∧ x≠C.header+104

def Candidate.FullDone {C : Config} [Fact C.p.Prime] (D : Candidate C)
    (K R S : ℕ) (raws : List ℤ) (words maps : List ℕ) (μ ν : ℕ→ℤ) : Prop :=
  D.Done K μ ν ∧ LightWeightedGlobalSeedScoreFull.Outputs C D.data R S raws words maps ν

/-- Strong candidate execution retains every actual next-prefix key and
literal wanted record, including the real dynamic header count. -/
theorem Candidate.run_full {C : Config} [Fact C.p.Prime] {D : Candidate C} {lim : Limits}
    {depth K R S : ℕ} {raws : List ℤ} {words maps : List ℕ} {μ : ℕ→ℤ}
    (G : D.FullGuard lim depth K R S raws words maps μ) :
    Meets lim (LightWeightedGlobalSeedScore.program C.p R S K raws words maps
      D.host.left.xs D.host.left.ys D.host.left.zs D.host.right.xs D.host.right.ys D.host.right.zs)
      176 depth C.argv μ (D.runtime K R S raws words maps)
      (fun r ν=>r=D.data.flag ∧ D.FullDone K R S raws words maps μ ν) := by
  have hh := G.toGuard.1.run_full G.retain D.leftHom D.rightHom D.queryRank
    (fun i : Fin D.host.front.count => WeightedGlobalNativePairMoments.Pair D.host i.val)
    (fun i => WeightedGlobalNativeTensorScore.originalLeft D.host C.J D.L i.val)
    (fun i => WeightedGlobalNativeTensorScore.originalRight D.host C.J D.Rvalues i.val) ((2 : ℤ)^D.twos)
    (by
      intro i a b c e
      rw [WeightedGlobalNativeTensorScore.score_eq_original_tensor,
        TernaryConvolution.factorial_eq_power_two,D.queryTwos i.val i.isLt])
    (by simpa only [Candidate.score,WeightedGlobalNativeTensorScore.pairedPotential,Nat.cast_sum] using G.toGuard.2)
  have hf := G.locations (C.flags+C.seed) (by simp)
  have hb := G.locations (C.scoreB+C.seed) (by simp)
  have hc := G.locations (C.scoreC+C.seed) (by simp)
  have hp := G.locations (C.scorePaired+C.seed) (by simp)
  have hh' : Meets lim (LightWeightedGlobalSeedScore.program C.p R S K raws words maps
      D.host.left.xs D.host.left.ys D.host.left.zs D.host.right.xs D.host.right.ys D.host.right.zs)
      176 depth C.argv μ (D.runtime K R S raws words maps)
      (fun r ν=>r=D.data.flag ∧ ∃ξ,
        (KeptInput C μ ξ ∧ LightWeightedGlobalSeedScoreFull.Outputs C D.data R S raws words maps ξ) ∧
        ν=Function.update (Function.update (Function.update (Function.update ξ
          (C.flags+C.seed) D.data.flag) (C.scoreB+C.seed) D.data.collisionB)
          (C.scoreC+C.seed) D.data.collisionC) (C.scorePaired+C.seed) (D.score K)) := by
    simpa only [Candidate.runtime,Candidate.score,WeightedGlobalNativeTensorScore.pairedPotential,Nat.cast_sum] using hh
  apply hh'.mono le_rfl
  rintro ret ν ⟨hr,ξ,⟨hkeep,ho⟩,hν⟩
  refine ⟨hr,⟨ξ,hkeep,hν⟩,?_⟩
  have same (x : ℕ) (hx : C.Bnew≤x) : ν x=ξ x := by
    rw [hν]
    simp only [Function.update_of_ne (show x≠C.scorePaired+C.seed by omega),
      Function.update_of_ne (show x≠C.scoreC+C.seed by omega),
      Function.update_of_ne (show x≠C.scoreB+C.seed by omega),
      Function.update_of_ne (show x≠C.flags+C.seed by omega)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [same _ (by omega)]
    exact ho.B i hi
  · intro i hi
    rw [same _ (by have := G.toGuard.1.append.BC; omega)]
    exact ho.Cvalues i hi
  · intro i hi
    rw [same _ (by have := G.toGuard.1.append.BC; have := G.toGuard.1.append.CO; omega)]
    exact ho.O i hi
  · intro i hi
    rw [same _ (by have := G.toGuard.1.append.BC; have := G.toGuard.1.append.CO; have := G.toGuard.1.wanted.targetEnd; omega)]
    exact ho.wanted i hi
  · rw [hν]
    simpa only [Function.update_of_ne hp.2.symm,Function.update_of_ne hc.2.symm,
      Function.update_of_ne hb.2.symm,Function.update_of_ne hf.2.symm] using ho.count

end ThreeSum.LightWeightedGlobalControllerFactory
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


