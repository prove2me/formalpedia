-- Prove2me | Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
-- name    : QuadraticPSTModels
-- status  : Definition
-- author  : @frederico.cancado
-- created : 2026-12-19T01:34:48.188906+00:00
-- url     : https://prove2.me/theorems/a206567b-2785-5d7a-a67f-ec6b116f4493
-- title:
--   Krawtchouk realizations and extrema for perfect state transfer
-- statement:
--   Let $J_d$ be the real symmetric path on $0,\ldots,d$ with successive weights $\sqrt{j(d+1-j)}$ for $1\le j\le d$. A realization in a simple graph with adjacency matrix $A$ is a partition with singleton end cells and a real matrix $S$ whose columns are positive unit vectors on their respective cells and zero outside them. Require
--   $$
--   S^\top S=I,\qquad AS=S(tJ_d).
--   $$
--   For integer $t>0$, $P_t(d)$ is the least order admitting this realization. For $E_t(d)$ the positive entries must also be constant within each column.
--
--   Separately, in a connected simple graph, perfect state transfer over distance $d$ means
--   $$
--   \exp(-i\tau A)e_u=\gamma e_v,\qquad \tau>0,\quad |\gamma|=1,\quad \operatorname{dist}(u,v)=d.
--   $$
--   The two extrema minimize vertex and edge counts independently. An optional diameter condition requires $\operatorname{diam}(G)=d$. The formal minima are infima in $\mathbb N$ and take value zero for an empty family.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, pp. 1–2, §1 and equations (1.1), (2.1). https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L14-L55

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Diam

open Matrix Finset Asymptotics Filter Topology
noncomputable section
namespace QuadraticPST

def J (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then Real.sqrt ((j.val * (d + 1 - j.val) : ℕ) : ℝ)
    else if j.val + 1 = i.val then Real.sqrt ((i.val * (d + 1 - i.val) : ℕ) : ℝ)
    else 0

variable {V : Type*} [Fintype V]

/-- A real partition matrix as in (2.1). No distances or rationality
assumed. "ordinary" requires the positive entries to be constant per cell.
An empty cell is impossible because the columns are orthonormal. -/
def Realizes (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (d t : ℕ) (ordinary : Bool) : Prop :=
  ∃ (r : V → Fin (d+1)) (S : Matrix V (Fin (d+1)) ℝ),
    (∀ x, (r x).val = 0 ↔ x = u) ∧ (∀ x, (r x).val = d ↔ x = v) ∧
    (∀ x, 0 < S x (r x)) ∧ (∀ x j, r x ≠ j → S x j = 0) ∧
    Sᵀ * S = 1 ∧ G.adjMatrix ℝ * S = S * ((t : ℝ) • J d) ∧
    (ordinary = true → ∀ x y, r x = r y → S x (r x) = S y (r y))

/-- Actual minimum order for the inverse problem, with singleton ends. -/
def least (ordinary : Bool) (t d : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W)
    (_ : DecidableRel G.Adj) (u v : W), Fintype.card W = n ∧ Realizes G u v d t ordinary}

/-- We only use these minima with t positive and d at least two. -/
def P := least false
def E := least true

/-- The unrestricted graph problem: the time may vary, but the distance is exact.
The switch additionally requires the transferring pair to be diametral. -/
def feasible (across : Bool) (d n m : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
    (_ : DecidableRel G.Adj) (u v : W) (τ : ℝ) (γ : ℂ),
    G.Connected ∧ G.dist u v = d ∧ (across = true → G.diam = d) ∧
    0 < τ ∧ ‖γ‖ = 1 ∧
    (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • G.adjMatrix ℂ)).mulVec
      (Pi.single u 1) = γ • (Pi.single v 1 : W → ℂ) ∧
    Fintype.card W = n ∧ G.edgeFinset.card = m

def minV (across : Bool) (d : ℕ) := sInf {n : ℕ | ∃ m, feasible across d n m}
def minE (across : Bool) (d : ℕ) := sInf {m : ℕ | ∃ n, feasible across d n m}

end QuadraticPST
end


