-- Prove2me | Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement
-- name    : ExPostPrivacy_Refinement
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:50:32.343539+00:00
-- url     : https://prove2.me/theorems/8d648dfd-02c4-56bc-973b-da4091968223
-- title:
--   Coupled Laplace and Brownian estimates
-- statement:
--   On a positive nonincreasing grid, prescribe the independent differences and terminal vector for every finite prefix. Define causal stops, the full report, its signed Gaussian loss formula and two privacy boundaries.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 Algorithm 1, Whitehouse et al. https://arxiv.org/pdf/2206.07234 §§3–4, Rogers et al. https://arxiv.org/pdf/2306.13824 §4

import Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Trace (d : ℕ) := ℕ → Vec d
abbrev Report (d : ℕ) := ℕ × Trace d

structure Schedule where
  t : ℕ → ℝ
  pos : ∀ n, 0 < t n
  dec : Antitone t

variable {d : ℕ}

def parts (n : ℕ) (i : Fin (n+1)) (w : Trace d) : Vec d :=
  if i.val = n then w n else w i.val - w (i.val+1)

def lapStep (s t : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((t / s)^2) • Measure.dirac 0 +
    ENNReal.ofReal (1 - (t / s)^2) • PrivLearn.Generic.laplace s

def LaplacePath (g : Schedule) (μ : Measure (Trace d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n : ℕ,
    iIndepFun (parts (d := d) n) μ ∧ ∀ i : Fin (n+1),
      μ.map (parts n i) = Measure.pi (fun _ : Fin d =>
        if i.val = n then PrivLearn.Generic.laplace (g.t n)
        else lapStep (g.t i.val) (g.t (i.val+1)))

def BrownianPath (g : Schedule) (μ : Measure (Trace d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n : ℕ,
    iIndepFun (parts (d := d) n) μ ∧ ∀ i : Fin (n+1),
      μ.map (parts n i) = Measure.pi (fun _ : Fin d => gaussianReal 0
        (Real.toNNReal (if i.val = n then g.t n else g.t i.val - g.t (i.val+1))))

structure Stop (d : ℕ) where
  index : Trace d → ℕ
  meas : Measurable index
  causal : ∀ u v n, clip n u = clip n v → (index u = n ↔ index v = n)

def shifted (μ : Measure (Trace d)) (a : Vec d) :=
  μ.map (fun w i => a + w i)

def Stop.observe (s : Stop d) (w : Trace d) : Report d := (s.index w, clip (s.index w) w)

def Stop.law (s : Stop d) (μ : Measure (Trace d)) (a : Vec d) :=
  (shifted μ a).map s.observe

def square (a : Vec d) := ∑ i, (a i)^2
def driftLoss (t : ℝ) (h z : Vec d) :=
  square h / (2*t) + (∑ i, h i * z i) / t

def mix (v γ β : ℝ) := Real.sqrt ((v + γ) * Real.log ((v + γ) / (γ * β^2)))
def envelope (D γ β t : ℝ) := D^2 / (2*t) + D / t * mix t γ β
def line (D a b t : ℝ) := D^2 / (2*t) + D * (a + b/t)

end
end ExPostPrivacy


