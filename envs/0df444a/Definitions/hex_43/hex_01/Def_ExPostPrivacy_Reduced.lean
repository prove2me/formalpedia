-- Prove2me | Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced
-- name    : ExPostPrivacy_Reduced
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:59:28.117425+00:00
-- url     : https://prove2.me/theorems/43015dc5-365c-5f85-8a27-4cb90cacd6e6
-- title:
--   ReducedAboveThreshold with a predictable test cost
-- statement:
--   The noise scale for each threshold is determined by the previous candidates. The threshold uses one shared jump process. Each score uses a fresh Laplace draw at twice the threshold scale. The release law sums the disjoint finite first-hit reports.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Algorithm 1, Section 5 and Appendix C

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

def Fresh (ν : Measure (ℕ → ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ iIndepFun (fun n (z : ℕ → ℝ) => z n) ν ∧
    ∀ n, ν.map (fun z => z n) = PrivLearn.Generic.laplace 1

structure Trials (X Y : Type) [MeasurableSpace Y] where
  Δ : ℝ
  pos : 0 < Δ
  η : ℝ
  U : ℝ
  floor_pos : 0 < η
  scale : ℕ → (ℕ → Y) → ℝ≥0
  past : ∀ n y z, (∀ i < n, y i = z i) → scale n y = scale n z
  meas : ∀ n, Measurable (scale n)
  dec : ∀ y, Antitone (fun n => scale n y)
  bounds : ∀ n y, η ≤ scale n y ∧ (scale n y : ℝ) ≤ U
  score : ℕ → Y → X → ℝ
  score_meas : ∀ n x, Measurable (fun y => score n y x)
  threshold : ℕ → ℝ

variable {X Y : Type} [MeasurableSpace Y]

def Trials.price (G : Trials X Y) (n : ℕ) (y : ℕ → Y) :=
  2 * G.Δ / G.scale n y

def Trials.sensitive (G : Trials X Y) (adj : X → X → Prop) : Prop :=
  ∀ n y x x', adj x x' → |G.score n y x - G.score n y x'| ≤ G.Δ

abbrev RandomTrial (Y : Type) := (ℕ → Y) × JumpSeed × (ℕ → ℝ)

def Trials.hit (G : Trials X Y) (x : X) (z : RandomTrial Y) (i : ℕ) : Prop :=
  G.threshold i + jumps G.η G.U (G.scale i z.1) z.2.1 ≤
    G.score i (z.1 i) x + 2 * (G.scale i z.1 : ℝ) * z.2.2 i

def Trials.first (G : Trials X Y) (x : X) (n : ℕ) : Set (RandomTrial Y) :=
  {z | G.hit x z n ∧ ∀ i < n, ¬ G.hit x z i}

def Trials.experiment (G : Trials X Y) (M : X → Measure (ℕ → Y)) (ν : Measure (ℕ → ℝ))
    (x : X) := (M x).prod ((jumpLaw G.η G.U).prod ν)

def Trials.release (G : Trials X Y) (M : X → Measure (ℕ → Y)) (ν : Measure (ℕ → ℝ))
    (x : X) : Measure (ℕ × (ℕ → Y)) :=
  Measure.sum (fun n =>
    ((G.experiment M ν x).restrict (G.first x n)).map (fun z => (n, clip n z.1)))

end
end ExPostPrivacy


