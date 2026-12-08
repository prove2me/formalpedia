-- Prove2me | Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
-- name    : MittenQLDPC_MittenCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:23.427146+00:00
-- url     : https://prove2.me/theorems/f99fe428-3cf4-5848-a8b9-3644fff3de33
-- title:
--   Mitten codes (Definition 4) and the $D_1,\dots,D_5$ block picture (2)
-- statement:
--   `row2 a₀ a₁` $=[a_0\ a_1]\in\mathcal R^{1\times2}$. `IsMittenForm a₀ a₁ b₀ b₁`: $a_0=g_1+g_2+g_3$, $a_1=e+g_4+g_5$, $b_0=h_1+h_2+h_3$, $b_1=e+h_4+h_5$ with the three group elements of each entry pairwise distinct (check weight 9), and $L(a_1)$, $R(b_1)$ full rank (invertible). `IsMittenCode`: `IsMittenForm` and $G$ non-abelian. The mitten code is $\mathrm{LP}([a_0\ a_1],[b_0\ b_1])$. `mittenVec d₁ … d₅` is the qubit vector with blocks $D_1=(0,0)$, $D_2=(0,1)$, $D_3=(1,0)$, $D_4=(1,1)$ of the first qubit block and $D_5$ the second block, which reproduces the matrices (2).
-- source:
--   arXiv:2607.28795v2, Definition 4, (1)-(2), p. 6

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix

noncomputable section

/-!
# Mitten codes (Definition 4) and the `D₁ … D₅` block picture of (2)

Bhardwaj et al., arXiv:2607.28795v2, Definition 4, (1)-(2), p. 6.

* `row2 a₀ a₁ = [a₀ a₁] ∈ R^{1×2}`.
* `IsMittenForm a₀ a₁ b₀ b₁`: the canonical form (1), `a₀ = g₁ + g₂ + g₃`, `a₁ = e + g₄ + g₅`,
  `b₀ = h₁ + h₂ + h₃`, `b₁ = e + h₄ + h₅`, with the three group elements of each entry pairwise
  distinct (so every entry has weight 3 and every check of (2) has weight 9: "check weight 9"), and
  `L(a₁)`, `R(b₁)` full rank, i.e. invertible `|G| × |G|` binary matrices.
* `IsMittenCode a₀ a₁ b₀ b₁`: `IsMittenForm` and `G` non-abelian. The mitten code is
  `LP(row2 a₀ a₁, row2 b₀ b₁)`; its rate `k/n = |G|/5|G| = 20%` is a consequence (Theorem 1/4), not
  an extra condition.
* `mittenVec d₁ d₂ d₃ d₄ d₅` is the qubit vector of `LP([a₀ a₁], [b₀ b₁])` with blocks
  `D₁ … D₅` of (2): for `1 × 2` base matrices Definition 10's first qubit block is indexed by
  `(i, j) ∈ Fin 2 × Fin 2` in row-major order, `D₁ = (0,0)`, `D₂ = (0,1)`, `D₃ = (1,0)`,
  `D₄ = (1,1)`, and `D₅` is the `r₁ r₂ = 1` block. (With these labels (A19)-(A20) give exactly the
  block matrices `H_X`, `H_Z` displayed in (2).)
-/

namespace MittenQLDPC

open ZSZLPCodes

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The `1 × 2` base matrix `[a₀ a₁]`. -/
def row2 (a₀ a₁ : GA G) : Matrix (Fin 1) (Fin 2) (GA G) := fun _ j => ![a₀, a₁] j

/-- An entry `x₁ + x₂ + x₃` with three pairwise distinct group elements. -/
def IsThreeTerm (a : GA G) (x₁ x₂ x₃ : G) : Prop :=
  a = gOf x₁ + gOf x₂ + gOf x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃

/-- The canonical form (1) with check weight 9 and `L(a₁)`, `R(b₁)` full rank (Definition 4,
without the non-abelian requirement). -/
def IsMittenForm (a₀ a₁ b₀ b₁ : GA G) : Prop :=
  (∃ g₁ g₂ g₃ g₄ g₅ : G, IsThreeTerm a₀ g₁ g₂ g₃ ∧ IsThreeTerm a₁ 1 g₄ g₅) ∧
  (∃ h₁ h₂ h₃ h₄ h₅ : G, IsThreeTerm b₀ h₁ h₂ h₃ ∧ IsThreeTerm b₁ 1 h₄ h₅) ∧
  IsUnit (Lrep a₁) ∧ IsUnit (Rrep b₁)

/-- A mitten code `LP([a₀ a₁], [b₀ b₁])` (Definition 4): canonical form (1), check weight 9,
`L(a₁)` and `R(b₁)` full rank, and `G` non-abelian. -/
def IsMittenCode (a₀ a₁ b₀ b₁ : GA G) : Prop :=
  IsMittenForm a₀ a₁ b₀ b₁ ∧ ∃ x y : G, x * y ≠ y * x

/-- The qubit vector with blocks `D₁, …, D₅` of (2) for a code `LP([a₀ a₁], [b₀ b₁])`. -/
def mittenVec (d₁ d₂ d₃ d₄ d₅ : G → ZMod 2) :
    LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G → ZMod 2
  | Sum.inl ((i, j), h) => ![![d₁, d₂], ![d₃, d₄]] i j h
  | Sum.inr (_, h) => d₅ h

end MittenQLDPC


