-- Prove2me | Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly
-- name    : ProperEqExtensive_Poly
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:09.731055+00:00
-- url     : https://prove2.me/theorems/c36055d6-abaa-5f37-9ae6-ea16c1257caf
-- title:
--   Two-player polytope games with explicit constraints; the Partition reduction game
-- statement:
--   An instance of Theorem 3.3's class: player 1's strategy set $X=\{x\in\mathbb R^{n_1}:Ax\le b\}$ with rational $A,b$; player 2's pure set $\{0,1\}$ (polytope $[0,1]$); a common utility $u(x,y)$ given by a circuit. It is valid when $X$ is nonempty and bounded and the circuit is well formed, multilinear with player 1 owning inputs $<n_1$ and player 2 input $n_1$, with one output. Given the vertex set $V_0$ of $X$, the represented polytope game has pure strategies $V_0$ and $\{0,1\}$ and both players receive $u$. "Player 2 deterministically plays $b$ in every normal-form proper equilibrium": the instance is valid and for the vertex set $V_0$ of $X$ every proper-equilibrium point has $y=b$. The Partition construction (p. 8): for $w\in\mathbb Z^d$, $X=\{(t,z)\in[0,1]\times\mathbb R^d:\|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\}$, $\tilde u(t,z)=-t/2+\langle w,z\rangle$, $\delta(t,z,y)=\frac{y}{3(1+\|w\|_1)}(1-\langle w,z\rangle-2t)$, $u=\tilde u+\delta$, and the two-player game with pure strategies the vertices of $X$ and $\{0,1\}$. $w$ has a Partition solution if $\langle w,z\rangle=0$ for some $z\in\{-1,1\}^d$.
--
--   **Formalization Note** $y$ is player 2's point in $[0,1]$, i.e. the probability of its pure strategy $1$; $y=0$ (resp. $1$) is "deterministically plays 0 (resp. 1)".
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Theorem 3.3 and its proof, p. 8 (PDF 10); §2.2.2, p. 7 (PDF 9)

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

noncomputable section

namespace ProperEqExtensive

open Classical

/-! ### Two-player polytope games with an explicit constraint description (§2.2.2, Thm 3.3) -/

/-- A two-player game instance as in Theorem 3.3: player 1's strategy set
`X = {x ∈ ℝ^{n₁} : A x ≤ b}` is given by explicit rational linear constraints, player 2's pure
strategy set is `{0, 1}` (so its polytope is `[0,1] ⊂ ℝ`), and the common (identical-interest)
utility is a multilinear arithmetic circuit with inputs `x_0, …, x_{n₁−1}` (player 1) and `y`
(player 2, input `n₁`). -/
structure PolyInst where
  n1 : ℕ
  mc : ℕ
  A : Fin mc → Fin n1 → ℚ
  b : Fin mc → ℚ
  circ : Circuit

namespace PolyInst

variable (I : PolyInst)

/-- Player 1's polytope `X = {x : A x ≤ b}`. -/
def X : Set (Fin I.n1 → ℝ) := {x | ∀ r, ∑ k, (I.A r k : ℝ) * x k ≤ I.b r}

/-- Strategy-space dimensions of the two players: `n₁` and `1`. -/
def dims : Fin 2 → ℕ := ![I.n1, 1]

/-- The common utility `u(x, y)` computed by the circuit. -/
def util (x : Fin I.n1 → ℝ) (y : ℝ) : ℝ :=
  I.circ.outVal (fun k => if h : k < I.n1 then x ⟨k, h⟩ else if k = I.n1 then y else 0) 0

/-- Validity: `X` is a nonempty bounded polyhedron (a convex compact polytope) and the circuit is a
well-formed multilinear circuit with `n₁ + 1` inputs, one output, player 1 owning inputs
`< n₁` and player 2 owning input `n₁`. -/
def Valid : Prop :=
  I.X.Nonempty ∧ Bornology.IsBounded I.X ∧ I.circ.HasShape (I.n1 + 1) 1 ∧
    I.circ.IsMultilinear (fun k => if k < I.n1 then 0 else 1)

/-- The represented polytope game, given the vertex set `V0` of `X`: player 1's pure strategies
are `V0`, player 2's are the points `0, 1 ∈ ℝ^1`, and both players receive `u`. -/
def game (V0 : Finset (Fin I.n1 → ℝ)) : VGame (Fin 2) (fun i => Fin (I.dims i)) where
  V := Fin.cases (motive := fun i => Finset (Fin (I.dims i) → ℝ)) V0
    (fun _ => {fun _ => 0, fun _ => 1})
  u := fun _ x => I.util (x 0) (x 1 ⟨0, by simp [PolyInst.dims]⟩)

/-- The profile `(x, y)` as a point of `ℝ^{n₁} × ℝ^1`. -/
def profile (x : Fin I.n1 → ℝ) (y : ℝ) : ∀ i, Fin (I.dims i) → ℝ :=
  Fin.cases (motive := fun i => Fin (I.dims i) → ℝ) x (fun _ _ => y)

/-- Player 2's point (the probability of its pure strategy `1`) in a profile. -/
def p2 (x : ∀ i, Fin (I.dims i) → ℝ) : ℝ := x 1 ⟨0, by simp [PolyInst.dims]⟩

/-- Code of the instance: `n₁`, the number of constraints, the rows of `A`, `b`, the circuit. -/
def enc : List Bool :=
  encNat I.n1 ++ encNat I.mc ++ encList encRatVec (List.ofFn I.A) ++ encRatVec I.b ++
    encCircuit I.circ

/-- On a valid instance, player 2 deterministically plays `b ∈ {0,1}` in every normal-form proper
equilibrium (`V0` is the vertex set of `X`). -/
def P2AlwaysPlays (b : ℝ) : Prop :=
  I.Valid ∧ ∃ V0 : Finset (Fin I.n1 → ℝ), (V0 : Set (Fin I.n1 → ℝ)) = Set.extremePoints ℝ I.X ∧
    ∀ x, (I.game V0).IsProperEqPoint x → I.p2 x = b

end PolyInst

/-! ### The Partition construction (proof of Theorem 3.3, p. 8, PDF 10) -/

section Partition

variable {d : ℕ}

/-- A Partition instance `w ∈ ℤ^d` has a solution `z ∈ {−1, 1}^d` with `⟨w, z⟩ = 0`. -/
def HasPartition (w : Fin d → ℤ) : Prop :=
  ∃ z : Fin d → ℤ, (∀ i, z i = 1 ∨ z i = -1) ∧ ∑ i, w i * z i = 0

/-- `‖w‖₁`. -/
def wnorm1 (w : Fin d → ℤ) : ℝ := ∑ i, |(w i : ℝ)|

/-- `⟨w, z⟩` for the point `v = (t, z) ∈ ℝ × ℝ^d` (coordinate `0` is `t`). -/
def wz (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) : ℝ := ∑ i, (w i : ℝ) * v i.succ

/-- Player 1's polytope `X = {(t,z) ∈ [0,1] × ℝ^d : ‖z‖_∞ ≤ 1 − t, ⟨w,z⟩ ≤ 1 − t}`. -/
def partX (w : Fin d → ℤ) : Set (Fin (d + 1) → ℝ) :=
  {v | 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ (∀ i : Fin d, |v i.succ| ≤ 1 - v 0) ∧ wz w v ≤ 1 - v 0}

/-- `ũ(t, z) = −t/2 + ⟨w, z⟩`. -/
def partUtilde (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) : ℝ := -(1 / 2) * v 0 + wz w v

/-- `δ(t, z, y) = y / (3(1 + ‖w‖₁)) · (1 − ⟨w, z⟩ − 2t)`. -/
def partDelta (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (y : ℝ) : ℝ :=
  y / (3 * (1 + wnorm1 w)) * (1 - wz w v - 2 * v 0)

/-- The common utility `u((t, z), y) = ũ(t, z) + δ(t, z, y)`. -/
def partU (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (y : ℝ) : ℝ := partUtilde w v + partDelta w v y

/-- Dimensions of the two players in the Partition game: `1 + d` and `1`. -/
def partDims (d : ℕ) : Fin 2 → ℕ := ![d + 1, 1]

/-- The two-player identical-interest polytope game of the reduction, given the vertex set `V0`
of `X`; player 2's pure strategies are `0, 1 ∈ ℝ^1`. -/
def partGame (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) :
    VGame (Fin 2) (fun i => Fin (partDims d i)) where
  V := Fin.cases (motive := fun i => Finset (Fin (partDims d i) → ℝ)) V0
    (fun _ => {fun _ => 0, fun _ => 1})
  u := fun _ x => partU w (x 0) (x 1 ⟨0, by simp [partDims]⟩)

/-- Player 2's point `y` (the probability of its pure strategy `1`) in a profile. -/
def partY (x : ∀ i, Fin (partDims d i) → ℝ) : ℝ := x 1 ⟨0, by simp [partDims]⟩

end Partition

end ProperEqExtensive


