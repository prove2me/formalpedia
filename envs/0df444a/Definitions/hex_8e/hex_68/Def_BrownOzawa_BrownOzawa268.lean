-- Prove2me | Definitions.hex_8e.hex_68.Def_BrownOzawa_BrownOzawa268
-- name    : BrownOzawa_BrownOzawa268
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:26.483027+00:00
-- url     : https://prove2.me/theorems/8e68b73a-6465-5090-895b-166d39e04dbe
-- title:
--   Følner condition, positive definite functions and overlap functions
-- statement:
--   Let $G$ be a group (no topology; a discrete group). `tr g F` is the translate $gF$ of a finite set $F$. $G$ satisfies the (one-sided) Følner condition `Folner G`: for every finite $E \subseteq G$ and $\varepsilon > 0$ there is a nonempty finite $F \subseteq G$ with $|F \setminus gF| < \varepsilon |F|$ for all $g \in E$. `PositiveDefinite u` means that for every $n$ and $g_1, \dots, g_n \in G$ the matrix $\bigl(u(g_i^{-1} g_j)\bigr)_{i,j}$ is positive semidefinite. `overlap F g` is $|F \cap gF| / |F|$.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 2.6.8 (Følner condition implies approximation by positive definite functions). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 2.6.8

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

noncomputable section
namespace BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

def tr (g : G) (F : Finset G) := F.map (Equiv.mulLeft g).toEmbedding

/-- One-sided Følner condition. For equal-size sets each side contributes
half the cardinality of the symmetric difference. -/
def Folner (G : Type*) [Group G] : Prop :=
  ∀ E : Finset G, ∀ ε : ℝ, 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ g ∈ E, ((F \ tr g F).card : ℝ) < ε * F.card

def PositiveDefinite (u : G → ℂ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G), (Matrix.of fun i j => u ((g i)⁻¹ * g j)).PosSemidef

def overlap (F : Finset G) (g : G) : ℂ :=
  ↑(((F ∩ tr g F).card : ℝ) / (F.card : ℝ))

end BrownOzawa268


