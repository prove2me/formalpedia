-- Prove2me | Definitions.hex_4d.hex_6b.Def_MOP_TopOne
-- name    : MOP_TopOne
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T11:15:50.088831+00:00
-- url     : https://prove2.me/theorems/4d6b0f32-79b9-572d-99a8-90ffe4ec7ced
-- title:
--   ガウス連想記憶の完全想起と中央値臨界次元
-- statement:
--   互いに独立なキーとターゲットの各座標を平均0・分散1/dのガウス分布で生成します。任意の実行列Wによる得点u_j^T W v_iについて、全ての正解が全ての競合を厳密に上回る事象とその確率を定めます。臨界次元は、その確率が1/2以上になる正の整数次元の最小値です。空集合のsInfは0となるため、別の補助命題で最小値の存在を明示的に要求します。
-- source:
--   Barnfield, Kim, Nichani, Lee and Lu, Sharp Capacity Thresholds in Linear Associative Memory: From Top-1 Retrieval to Tail-Average Learning, arXiv:2605.05189v2 (19 Aug 2026), Sections 1-2, equations (1)-(3), (12)-(13), (22), Conjecture 1. https://arxiv.org/html/2605.05189v2

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal

namespace MindUploadOpen.TopOne

abbrev Sample (n d : ℕ) := (Bool × Fin n × Fin d) → ℝ
abbrev Memory (d : ℕ) := Fin d → Fin d → ℝ

def score {n d : ℕ} (W : Memory d) (x : Sample n d) (j i : Fin n) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, x (false, j, a) * W a b * x (true, i, b)

def Retrieves {n d : ℕ} (W : Memory d) (x : Sample n d) : Prop :=
  ∀ i j : Fin n, j ≠ i → score W x j i < score W x i i

def gaussianLaw (n d : ℕ) : Measure (Sample n d) :=
  Measure.pi (fun _ : Bool × Fin n × Fin d =>
    gaussianReal 0 (1 / (d : ℝ≥0)))

def retrievalProbability (n d : ℕ) : ℝ :=
  (gaussianLaw n d {x | ∃ W : Memory d, Retrieves W x}).toReal

def criticalDimension (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ (1 / 2 : ℝ) ≤ retrievalProbability n d}

def dimensionRatio (n d : ℕ) : ℝ :=
  (d : ℝ) ^ 2 / ((n : ℝ) * Real.log n)

end MindUploadOpen.TopOne


