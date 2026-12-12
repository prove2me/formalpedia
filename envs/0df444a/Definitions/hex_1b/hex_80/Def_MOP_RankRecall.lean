-- Prove2me | Definitions.hex_1b.hex_80.Def_MOP_RankRecall
-- name    : MOP_RankRecall
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:26:16.970379+00:00
-- url     : https://prove2.me/theorems/1b808dc3-4afb-5fda-bbb3-8e5d49e66a39
-- title:
--   Coupled and decoupled models of low-rank associative memory and the capacity function
-- statement:
--   We define a model in which $p$ pairs of keys and targets generated from standard Gaussian coordinates are stored by a product $QR^{\mathsf T}$ of two $d\times m$ real matrices. In the coupled model all queries share the same target set; in the decoupled model independent target candidates are generated for each query. Exact recall requires the correct candidate to have a strictly larger score than every incorrect candidate. We also define the capacity function from the quarter-circle density and its quantile.
-- source:
--   Giorlandino et al., Factual recall in linear associative memories: sharp asymptotics and mechanistic insights, arXiv:2605.10795v2 (4 Nov 2026), Section 2 equations (1)-(3), Conjecture 1; Section 5.3 equation (9), Theorem 1 and Remark 1; Section 6. https://arxiv.org/html/2605.10795v2

import Definitions.hex_4d.hex_6b.Def_MOP_TopOne
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal

namespace MindUploadOpen.RankRecall

open MindUploadOpen.TopOne

def factorMemory {d m : ℕ} (Q R : Fin d → Fin m → ℝ) : Memory d :=
  fun a b => ∑ h : Fin m, Q a h * R b h

def coupledLaw (p d : ℕ) : Measure (Sample p d) :=
  Measure.pi (fun _ : Bool × Fin p × Fin d => gaussianReal 0 1)

def coupledProbability (p d m : ℕ) : ℝ :=
  (coupledLaw p d {x | ∃ Q R : Fin d → Fin m → ℝ,
    Retrieves (factorMemory Q R) x}).toReal

abbrev DecoupledSample (p d : ℕ) :=
  ((Fin p × Fin d) ⊕ (Fin p × Fin p × Fin d)) → ℝ

def decoupledScore {p d : ℕ} (W : Memory d) (x : DecoupledSample p d)
    (j i : Fin p) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d,
    x (Sum.inr (i, j, a)) * W a b * x (Sum.inl (i, b))

def DecoupledRetrieves {p d : ℕ} (W : Memory d) (x : DecoupledSample p d) : Prop :=
  ∀ i j : Fin p, j ≠ i → decoupledScore W x j i < decoupledScore W x i i

def decoupledLaw (p d : ℕ) : Measure (DecoupledSample p d) :=
  Measure.pi (fun _ : (Fin p × Fin d) ⊕ (Fin p × Fin p × Fin d) =>
    gaussianReal 0 1)

def decoupledProbability (p d m : ℕ) : ℝ :=
  (decoupledLaw p d {x | ∃ Q R : Fin d → Fin m → ℝ,
    DecoupledRetrieves (factorMemory Q R) x}).toReal

def quarterCircleDensity (s : ℝ) : ℝ :=
  (1 / Real.pi) * Real.sqrt (4 - s ^ 2)

def quarterCircleQuantile (t : ℝ) : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc 0 2 ∧
    t ≤ ∫ z in (0 : ℝ)..s, quarterCircleDensity z}

def criticalCapacity (κ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in quarterCircleQuantile (1 - κ)..(2 : ℝ),
    quarterCircleDensity s * s ^ 2

def loadRatio (p d : ℕ) : ℝ :=
  ((p : ℝ) * Real.log p) / (d : ℝ) ^ 2

end MindUploadOpen.RankRecall


