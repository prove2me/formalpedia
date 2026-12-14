-- Prove2me | Definitions.hex_a9.hex_99.Def_WSubmissionWeightedGlobalTernaryArenaPrefixPotential
-- name    : WSubmissionWeightedGlobalTernaryArenaPrefixPotential
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:05:52.450741+00:00
-- url     : https://prove2.me/theorems/a999f5ef-ae40-5f80-b78c-3cd057d9d60c
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPrefixPotential
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_4f.hex_94.Def_WSubmissionWeightedGlobalTernaryArenaPrefixPairs
import Definitions.hex_19.hex_ee.Def_WSubmissionThreeSumTernaryPairedMinorReindex
import Definitions.hex_80.hex_e9.Def_WSubmissionWeightedGlobalTernaryNativeTensorScore
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixPotential
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCoverLocal
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaPrefixGroups WeightedGlobalArenaPrefixPairs
open WeightedGlobalNativePrefixLineage TernaryPairedPotential TernaryPairedContraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
variable {p m F Λ : ℕ} [Fact p.Prime]
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (I : Input) (L R : ℕ→Fin Λ→ℤ)
    (row : ℕ→(Fin Λ→ZMod p)→ₗ[ZMod p] ZMod p) (root : ℕ→ℕ→ZMod p)
    (Q : WeightedGlobalGoodOutputCatalog.Output m)

abbrev Index (r K : ℕ) := Σ j : Fin (S (r := r) maps τ cap I L R row root Q).front.count,
  Fin K→WeightedGlobalNativePairMoments.Pair (S (r := r) maps τ cap I L R row root Q) j.val

def equiv (r K : ℕ) : Index maps τ cap I L R row root Q r K≃
    (M maps τ cap I L R row root).Index r K :=
  Equiv.sigmaCongr (groupEquiv maps τ cap I L R row root r)
    (fun j => Equiv.piCongrRight (fun _ : Fin K => pairEquiv (maps := maps) (τ := τ) (cap := cap)
      (I := I) (L := L) (R := R) (row := row) (root := root) (Q := Q) j))

def matrix {r K : ℕ} (x : Index maps τ cap I L R row root Q r K) :
    Matrix (Fin (K+K)) (Fin Λ) ℤ := fun i =>
  Sum.elim (fun k => L (x.2 k).val.1.1) (fun k => R (x.2 k).val.2.1) (finSumFinEquiv.symm i)

theorem matrix_equiv {r K : ℕ} (x : Index maps τ cap I L R row root Q r K) :
    (M maps τ cap I L R row root).matrix (equiv maps τ cap I L R row root Q r K x)=
      matrix maps τ cap I L R row root Q x := rfl

def value (r K : ℕ) : ℕ := potential (matrix maps τ cap I L R row root Q (r := r) (K := K))

/-- Literal physical positions, local dictionary tuple indices, actual wanted
ordinals and every K-tuple are in bijection with the retained prefix model. -/
theorem value_eq_model (r K : ℕ) : value maps τ cap I L R row root Q r K=
    potential ((M maps τ cap I L R row root).matrix (r := r) (K := K)) := by
  unfold value potential
  have hh := (equiv maps τ cap I L R row root Q r K).sum_comp
    (fun x => minorWeight ((M maps τ cap I L R row root).matrix x))
  simpa only [matrix_equiv] using hh

theorem value_eq_native {J : ℕ} (maps : Fin F→Weight m p) (τ cap : ℕ) (I : Input)
    (A B : ℕ→ℕ→ℤ) (row : ℕ→(Fin (J+2)→ZMod p)→ₗ[ZMod p] ZMod p)
    (root : ℕ→ℕ→ZMod p) (Q : WeightedGlobalGoodOutputCatalog.Output m) (r K : ℕ) :
    value maps τ cap I (fun i t => A i t.val) (fun i t => B i t.val) row root Q r K=
      WeightedGlobalNativeTensorScore.pairedPotential
        (S (r := r) maps τ cap I (fun i t => A i t.val) (fun i t => B i t.val) row root Q) K J A B := by
  unfold value potential WeightedGlobalNativeTensorScore.pairedPotential
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro e he
  rw [TernaryPairedMinorReindex.paired_rowWeight]
  rfl

end ThreeSum.WeightedGlobalArenaPrefixPotential
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


