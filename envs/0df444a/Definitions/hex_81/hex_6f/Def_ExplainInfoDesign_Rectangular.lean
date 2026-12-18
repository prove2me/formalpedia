-- Prove2me | Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular
-- name    : ExplainInfoDesign_Rectangular
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:03.761961+00:00
-- url     : https://prove2.me/theorems/816f553a-8ef4-5453-b3f3-ea0021c5d37b
-- title:
--   Axis-aligned rectangles, K-rectangular policies and OPT^rect_I(K) (Section 4.2)
-- statement:
--   **Rectangular policies** (Section 4.2, p. 21). An axis-aligned rectangle (rectangular prism) in $\mathbb R^m$ is a product of intervals (open, closed, half-open, degenerate or empty). A **$K$-rectangular policy** partitions $[0,1]^m$ into at most $K$ axis-aligned rectangles (every state lies in exactly one) and reveals which rectangle contains the state. $\mathrm{OPT}^{\mathrm{rect}}_{\mathcal I}(K)$ is the optimal expected utility over them (real supremum).
--
--   **Formalization Note.** The rectangles form a genuine set partition: unlike convex-partitional policies, no randomization at boundaries. This is the reading under which Proposition 4.1 holds for the discrete prior of Example 4.1 (with boundary randomization the cut $y=1/2$, sending $(1,0.5)$ below and $(0,0.5)$ above, induces $(0.5,0.25)$ and $(0.5,0.75)$ with utility $1$).
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Section 4.2, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling

open MeasureTheory Set

namespace ExplainInfoDesign

/-- An axis-aligned rectangle (rectangular prism) in `ℝ^m` (Section 4.2, p. 21): a product
`I_1 × ⋯ × I_m` of intervals of `ℝ` (each `I_k` order-connected: open, closed, half-open,
degenerate or empty). -/
def IsBox {m : ℕ} (R : Set (Fin m → ℝ)) : Prop :=
  ∃ I : Fin m → Set ℝ, (∀ k, (I k).OrdConnected) ∧ R = Set.univ.pi I

/-- `π` is a `K`-rectangular information policy (Section 4.2, p. 21): `[0, 1]^m` is partitioned
into at most `K` axis-aligned rectangles `R_1, …, R_K` (every state lies in exactly one of them),
and `π` reveals which rectangle contains the state: every state of `R_s` is sent signal `s` with
probability one.

**Formalization Note.** A genuine set partition, without randomization on rectangle boundaries
(this matters for the discrete prior of Example 4.1). -/
def IsRectangular {m K : ℕ} (π : Scheme (Fin m → ℝ) K) : Prop :=
  ∃ R : Fin K → Set (Fin m → ℝ), (∀ s, IsBox (R s)) ∧ (∀ s, R s ⊆ cube m) ∧
    (∀ θ ∈ cube m, ∃! s, θ ∈ R s) ∧ ∀ s, ∀ θ ∈ R s, π.sig s θ = 1

/-- `OPT^rect_I(K)`, the optimal expected utility over `K`-rectangular policies (Section 4.2,
p. 21). Real supremum, as for `OPT`. -/
noncomputable def OPTrect {m : ℕ} (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ) (K : ℕ) : ℝ :=
  ⨆ π : {π : Scheme (Fin m → ℝ) K // IsRectangular π}, expUtil F u π.1

end ExplainInfoDesign


