-- Prove2me | Definitions.hex_e5.hex_d9.Def_PersuadeLearn_Grid
-- name    : PersuadeLearn_Grid
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:42.749511+00:00
-- url     : https://prove2.me/theorems/e5d91446-d9b5-5b59-947f-8d8fda9d9fb3
-- title:
--   Grids and the random-walk kernel (§2.4)
-- statement:
--   A grid $\Gamma=\{z_j\}_{j\in Z}\subseteq[0,1]$ has an index set $Z=\mathbb Z\cap[a,b]$ (finite, one-sided or two-sided infinite) and strictly increasing points. The random-walk transition from $z_j$ is $\delta_{z_j}$ at a finite endpoint $j\in\{a,b\}$ and otherwise $\frac{z_{j+1}-z_j}{z_{j+1}-z_{j-1}}\delta_{z_{j-1}}+\frac{z_j-z_{j-1}}{z_{j+1}-z_{j-1}}\delta_{z_{j+1}}$. A kernel represents the random walk on $\Gamma$ if it is a probability kernel on $[0,1]$ with these values on $\Gamma$ (the paper defines it only on $\Gamma$).
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2.4, p. 11, and Section 4, p. 19 (PDF 11, 19)

import Mathlib
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- A grid `Γ = {z_j}_{j ∈ Z} ⊆ [0, 1]` (arXiv:2407.13964v1, Section 2.4, p. 11, and Section 4,
p. 19 (PDF 11, 19)): an index set `Z` and the points `z_j`. Well-formedness (`Grid.WF`) is a
separate predicate. -/
structure Grid where
  /-- The index set `Z = ℤ ∩ [a, b]`, `a ∈ ℤ ∪ {−∞}`, `b ∈ ℤ ∪ {+∞}`. -/
  idx : Set ℤ
  /-- The grid points `z_j ∈ [0, 1]`; only `j ∈ idx` matter. -/
  z : ℤ → Belief

/-- Well-formedness of a grid (arXiv:2407.13964v1, p. 11 (PDF 11)): the index set is an integer
interval `ℤ ∩ [a, b]` (finite, one-sided or two-sided infinite; i.e. order-connected) and
`z_i > z_j` for `i > j` in it. -/
def Grid.WF (Γ : Grid) : Prop := Γ.idx.OrdConnected ∧ StrictMonoOn Γ.z Γ.idx

/-- The set of grid points `Γ = {z_j : j ∈ Z}`. -/
def Grid.pts (Γ : Grid) : Set Belief := Γ.z '' Γ.idx

/-- `j` is an interior index: both neighbours `j − 1`, `j + 1` are indices, i.e. `j ∉ {a, b}`. -/
def Grid.IsInterior (Γ : Grid) (j : ℤ) : Prop := j - 1 ∈ Γ.idx ∧ j + 1 ∈ Γ.idx

open Classical in
/-- The random-walk transition from `z_j` (arXiv:2407.13964v1, Section 2.4, p. 11 (PDF 11)):
`σ(z_j) = δ_{z_j}` if `j ∈ {a, b}` (a finite endpoint), and otherwise
`σ(z_j) = (z_{j+1} − z_j)/(z_{j+1} − z_{j−1}) δ_{z_{j−1}} + (z_j − z_{j−1})/(z_{j+1} − z_{j−1}) δ_{z_{j+1}}`. -/
noncomputable def rwStep (Γ : Grid) (j : ℤ) : Measure Belief :=
  if Γ.IsInterior j then
    ENNReal.ofReal (((Γ.z (j + 1) : ℝ) - Γ.z j) / ((Γ.z (j + 1) : ℝ) - Γ.z (j - 1))) •
        Measure.dirac (Γ.z (j - 1)) +
      ENNReal.ofReal (((Γ.z j : ℝ) - Γ.z (j - 1)) / ((Γ.z (j + 1) : ℝ) - Γ.z (j - 1))) •
        Measure.dirac (Γ.z (j + 1))
  else Measure.dirac (Γ.z j)

/-- `σ` is a kernel that represents the random walk on `Γ` (arXiv:2407.13964v1, Section 2.4,
p. 11 (PDF 11)): a probability kernel on `[0, 1]` with `σ(z_j) = rwStep Γ j` for every grid
index `j`.

**Formalization Note.** The paper defines `σ` only on `Γ`. A kernel in Lean is defined on all of
`[0, 1]`, so the predicate fixes the values on `Γ` and leaves the others free (any
mean-preserving choice). A random-walk martingale (`X_1 ∼ δ_{z_j}`, `σ_t = σ`) never leaves `Γ`,
so no quantity of the model depends on the values off `Γ`. -/
def IsRandomWalkKernel (Γ : Grid) (σ : Kernel Belief Belief) : Prop :=
  IsProbKernel σ ∧ ∀ j ∈ Γ.idx, σ (Γ.z j) = rwStep Γ j

end PersuadeLearn


