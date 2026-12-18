-- Prove2me | Definitions.hex_d8.hex_1f.Def_PersuadeLearn_Domination
-- name    : PersuadeLearn_Domination
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:18.114676+00:00
-- url     : https://prove2.me/theorems/d81f6e37-fba6-56b5-821f-ed41e1e8285c
-- title:
--   First-order dominance $\preceq_F$, FOSD kernels and domination $\preceq_D$ (Definition 4)
-- statement:
--   $\psi\preceq_F\mu$ iff $\psi([x,1])\le\mu([x,1])$ for all $x\in[0,1]$ (masses may differ). A FOSD kernel is a Markov kernel with $\varphi(x)([x,1])=1$. $\psi\preceq_D\mu$ iff $\rho\circ\varphi\circ\psi\le\mu$ for some FOSD kernel $\varphi$ and some probability kernel $\rho$.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 4.4 and Definition 4, p. 23 (PDF 23)

import Mathlib
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- First-order stochastic dominance between positive measures (arXiv:2407.13964v1, Section 4.4,
p. 23 (PDF 23)): `ψ ⪯_F μ` iff `μ([x, 1]) ≥ ψ([x, 1])` for every `x ∈ [0, 1]`. The masses
may differ. -/
def FOSDLE (ψ μ : Measure Belief) : Prop :=
  ∀ x : Belief, ψ {y | x ≤ y} ≤ μ {y | x ≤ y}

/-- A FOSD kernel (arXiv:2407.13964v1, p. 23 (PDF 23)): a measurable `φ : [0, 1] → Δ([0, 1])`
with `φ(x)([x, 1]) = 1` for every `x` (the definition prints the letter `ρ` for `φ`). -/
def IsFOSDKernel (φ : Kernel Belief Belief) : Prop :=
  IsMarkovKernel φ ∧ ∀ x : Belief, φ x {y | x ≤ y} = 1

/-- Domination, Definition 4 (arXiv:2407.13964v1, p. 23 (PDF 23)): `μ` dominates `ψ`
(`ψ ⪯_D μ`) if there are a FOSD kernel `φ` and a probability kernel `ρ` with
`ρ ∘ φ ∘ ψ ≤ μ` (setwise). -/
def DomLE (ψ μ : Measure Belief) : Prop :=
  ∃ φ ρ : Kernel Belief Belief, IsFOSDKernel φ ∧ IsProbKernel ρ ∧ (ψ.bind φ).bind ρ ≤ μ

end PersuadeLearn


