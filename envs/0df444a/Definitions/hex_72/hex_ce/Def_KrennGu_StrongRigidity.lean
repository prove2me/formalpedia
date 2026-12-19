-- Prove2me | Definitions.hex_72.hex_ce.Def_KrennGu_StrongRigidity
-- name    : KrennGu_StrongRigidity
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-18T20:33:21.097363+00:00
-- url     : https://prove2.me/theorems/72ceef0d-3ad3-58eb-b629-2615af37fd9a
-- title:
--   Local rigidity data for Krenn--Gu weightings at $D=N-2$
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Here $D=N-2$. Local data at a vertex $u$ consist of its locked neighbours $v_c(u)$, its remaining neighbour $w(u)$ and an active set $S(u)$ with $|S(u)|\le2$, satisfying the six properties of strengthened pure-edge rigidity. An edge is pure of colour $c$ if its only nonzero weight is the one with both endpoint colours $c$.
--
--   This file defines the local data, pure edges, low-active vertices, active pure incidences and isolated endpoint rows. The coefficient property for an active colour $c$ states that there are nonzero $P,C$ and a vector $q$ with
--
--   $$W_{uw}^{jk}P+W_{uv_c}^{jc}q_k=C\,\mathbf 1_{j=k=c}.$$
--
--   These notions are used to count pure edges around vertices with two active colours.
-- source:
--   Krenn--Gu formalization notes (November 2026), work_d_n_sub_2/lean_structural. Equation system as in arXiv:2611.26300.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem

set_option autoImplicit false

namespace KrennGu.StrongRigidity

section
variable {F : Type*} [Field F] {D : ℕ}

/-- The left rank-one factor is the actual locked column, not an arbitrary
factor obtained after forgetting its relation to the weighted source. -/
def ActualColumnIdentity (M : Fin D → Fin D → F) (A : Fin D → F)
    (c : Fin D) : Prop :=
  ∃ P C : F, P ≠ 0 ∧ C ≠ 0 ∧ ∃ q : Fin D → F, ∀ j k,
    M j k * P + A j * q k = if j = c ∧ k = c then C else 0

variable {N : ℕ}

/-- Coherent local witnesses, retaining the actual-column identity from
the constructive Theorem-B proof. -/
structure LocalData (W : WeightsN N (N - 2) F) (u : Fin N) where
  locked : Fin (N - 2) ↪ {v : Fin N // v ≠ u}
  unlocked : Fin N
  unlocked_ne : unlocked ≠ u
  locked_ne_unlocked : ∀ c, (locked c).1 ≠ unlocked
  active : Finset (Fin (N - 2))
  card_le : active.card ≤ 2
  locking : ∀ c, (∀ j a, a ≠ c → W (mkEdge u (locked c).1 j a) = 0) ∧
    (∃ j, W (mkEdge u (locked c).1 j c) ≠ 0)
  inactive_pure : ∀ c, c ∉ active →
    (∀ j a, (j ≠ c ∨ a ≠ c) → W (mkEdge u (locked c).1 j a) = 0) ∧
    W (mkEdge u (locked c).1 c c) ≠ 0
  unlocked_support : active.card = 2 → ∀ j k,
    (j ∉ active ∨ k ∉ active) → W (mkEdge u unlocked j k) = 0
  locked_support : active.card = 2 → ∀ c ∈ active, ∀ j,
    j ∉ active → W (mkEdge u (locked c).1 j c) = 0
  zero_active : (∀ j k, W (mkEdge u unlocked j k) = 0) → active = ∅
  coefficient : ∀ c ∈ active,
    ActualColumnIdentity (fun j k => W (mkEdge u unlocked j k))
      (fun j => W (mkEdge u (locked c).1 j c)) c

/-- A pure color edge has just one nonzero diagonal entry. -/
def PureEdge (W : WeightsN N (N - 2) F) (u v : Fin N)
    (c : Fin (N - 2)) : Prop :=
  (∀ j k, (j ≠ c ∨ k ≠ c) → W (mkEdge u v j k) = 0) ∧
    W (mkEdge u v c c) ≠ 0

noncomputable def lowActiveVertices {W : WeightsN N (N - 2) F}
    (data : ∀ u : Fin N, LocalData W u) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun u => (data u).active.card ≤ 1)

noncomputable def activePureIncidences (W : WeightsN N (N - 2) F)
    (data : ∀ u : Fin N, LocalData W u) : Finset (Fin N × Fin (N - 2)) := by
  classical
  exact Finset.univ.filter (fun uc => (data uc.1).active.card = 2 ∧
    uc.2 ∈ (data uc.1).active ∧
      PureEdge W uc.1 ((data uc.1).locked uc.2).1 uc.2)

end

section
variable {F : Type*} [Zero F] {N D : ℕ}

/-- In a fixed endpoint color, only the specified neighbor may carry any
nonzero entry. Other colors at the remote endpoint remain unrestricted. -/
def EndpointRowIsolated (W : WeightsN N D F) (u : Fin N)
    (c : Fin D) (v : Fin N) : Prop :=
  ∀ z : Fin N, z ≠ u → z ≠ v → ∀ b : Fin D, W (mkEdge u z c b) = 0

end

end KrennGu.StrongRigidity


