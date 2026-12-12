-- Prove2me | Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps
-- name    : ExPostPrivacy_Jumps
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:58:26.465585+00:00
-- url     : https://prove2.me/theorems/dd24e0c8-16f9-5fb9-866b-133b28372d14
-- title:
--   Marked Poisson construction of Laplace noise
-- statement:
--   On a deterministic interval $[\eta,U]$, draw a Poisson count of mean $2\log(U/\eta)$ and independent log-uniform jump times. Start with a fresh Laplace draw at scale $\eta$ and add independent marks scaled by their jump times. Coordinates use independent seeds.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Equation (6), Definition 4.1 and Appendix D

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

abbrev Marks := Σ n : ℕ, Fin n → ℝ × ℝ
abbrev JumpSeed := ℝ × Marks

def jumpLaw (η U : ℝ) : Measure JumpSeed :=
  let mark := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (PrivLearn.Generic.laplace 1)
  let N := poissonMeasure (Real.toNNReal (2 * Real.log (U / η)))
  (PrivLearn.Generic.laplace η).prod
    (N.bind fun n => (Measure.pi (fun _ : Fin n => mark)).map (Sigma.mk n))

def jumpTime (η U u : ℝ) := η * Real.exp (u * Real.log (U / η))

def jumps (η U : ℝ) (t : ℝ≥0) (z : JumpSeed) : ℝ :=
  z.1 + ∑ i : Fin z.2.1,
    let r := jumpTime η U (z.2.2 i).1
    if r ≤ t then r * (z.2.2 i).2 else 0

variable {d : ℕ}

def jumpVector (η U : ℝ) (t : ℝ≥0) (w : Fin d → JumpSeed) : Vec d :=
  fun j => jumps η U t (w j)

def jumpProduct (d : ℕ) (η U : ℝ) := Measure.pi (fun _ : Fin d => jumpLaw η U)

def jumpReport (T : Clock d) (η U : ℝ) (s : Stop d) (a : Vec d) :=
  stopped T (jumpVector η U) (jumpProduct d η U) s a

end
end ExPostPrivacy


