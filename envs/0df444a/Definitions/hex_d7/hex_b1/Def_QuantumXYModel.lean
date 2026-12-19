-- Prove2me | Definitions.hex_d7.hex_b1.Def_QuantumXYModel
-- name    : QuantumXYModel
-- status  : Definition
-- author  : @alingalatan
-- created : 2026-12-18T19:37:48.063014+00:00
-- url     : https://prove2.me/theorems/d7b1f229-aebb-591f-82c5-f56c036f4b5a
-- title:
--   The weighted XY Hamiltonian, block products and fair-bit inputs
-- statement:
--   Let $V$ be finite with decidable equality. Weights $w_{ij}$ are symmetric and nonnegative with $w_{ii}=0$. A state is a complex vector indexed by bit strings in $\{0,1\}^V$. The Pauli operators $X_i,Y_i$ flip bit $i$, with $Y_i$ multiplying the resulting amplitude at string $b$ by $(2b_i-1)\mathrm i$. The real energy is
--   $$
--   E_W(\psi)=\operatorname{Re}\langle\psi,H_W\psi\rangle,\qquad
--   H_W=\tfrac12\sum_{i,j}w_{ij}(I-X_iX_j-Y_iY_j).
--   $$
--   A block product factors coordinatewise over a disjoint set of pairs and all remaining singletons. Every local factor has norm one. The pairs can have weight zero.
--
--   For $n=|V|$, let $K=10^{20}(n+1)$, $m=(2K^2+1)^2$ and $d=1+\lfloor\log_2(4Km)\rfloor$. A word of length $k$ is an integer from $0$ to $2^k-1$. Each vertex receives a word of length $d$. See [the block predicate](https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/Partition.lean#L10-L26) and [Galatan, v2](https://doi.org/10.5281/zenodo.25395811).
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/RawEnergy.lean#L12-L16

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-! The quantum XY Hamiltonian on complex amplitudes indexed by bit strings,
normalized products on disjoint blocks of size one or two, and fair sampling words.
Definitions extracted from Alin Galatan's QuantumXY package, revision 2decf4493.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace QuantumXY

structure Weights (V : Type*) where
  w : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i
  diag : ∀ i, w i i = 0

namespace Refined

def touch {V : Type*} (e a : V × V) : Prop :=
  a.1 = e.1 ∨ a.1 = e.2 ∨ a.2 = e.1 ∨ a.2 = e.2

end Refined

namespace Qubit

abbrev State (V : Type*) [Fintype V] [DecidableEq V] :=
  EuclideanSpace ℂ (V → Bool)

variable {V : Type*} [DecidableEq V]

def toggle (i : V) (b : V → Bool) : V → Bool :=
  fun j => if j = i then !(b j) else b j

def phase (a : Bool) : ℂ := if a then Complex.I else -Complex.I

variable [Fintype V]

def gate (i : V) (f : Bool → ℂ) : State V →ₗ[ℝ] State V where
  toFun x := WithLp.toLp 2 fun b => f (b i) * x (toggle i b)
  map_add' x y := by
    apply PiLp.ext
    intro b
    exact mul_add (f (b i)) (x (toggle i b)) (y (toggle i b))
  map_smul' r x := by
    apply PiLp.ext
    intro b
    change f (b i) * (r • x (toggle i b)) = r • (f (b i) * x (toggle i b))
    rw [mul_smul_comm]

def X (i : V) := gate i (fun _ => 1)
def Y (i : V) := gate i phase

end Qubit

namespace Qubit

variable {V : Type*} [DecidableEq V]

def hit (i : V) (e : V × V) : Prop := e.1 = i ∨ e.2 = i

end Qubit

namespace Qubit
open Refined
variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
def singles (E : Finset (V × V)) : Finset V :=
  Finset.univ.filter fun i => ∀ e ∈ E, ¬hit i e

def Separated (E : Finset (V × V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧ (∀ e ∈ E, ∀ a ∈ E, touch e a → e = a)

/-- Coordinate definition of a tensor product over normalized blocks of
size at most two. The predicate is independent of the graph and rounding. -/
def BlockProduct (ψ : State V) : Prop :=
  ∃ (E : Finset (V × V)) (one : V → Bool → ℂ) (two : V × V → Bool → Bool → ℂ),
    Separated E ∧
    (∀ i ∈ singles E, ‖one i false‖^2 + ‖one i true‖^2 = 1) ∧
    (∀ e ∈ E, ‖two e false false‖^2 + ‖two e false true‖^2 +
      ‖two e true false‖^2 + ‖two e true true‖^2 = 1) ∧
    ∀ x : V → Bool, ψ x = (∏ i ∈ singles E, one i (x i)) *
      ∏ e ∈ E, two e (x e.1) (x e.2)

end Qubit

namespace Weights
open Qubit

variable {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V)

def operator (ψ : State V) : State V :=
  ∑ e : V × V, (W.w e.1 e.2 / 2) •
    (ψ - (X e.1 (X e.2 ψ) + Y e.1 (Y e.2 ψ)))

def energy (ψ : State V) := inner ℝ ψ (W.operator ψ)

end Weights

namespace Dyadic

abbrev Word (k : ℕ) := Fin (2^k)

def bits (α : Type*) [Fintype α] (K : ℕ) := Nat.log 2 (4 * K * Fintype.card α) + 1

end Dyadic

namespace Grid
open _root_.QuantumXY.Dyadic

variable (K : ℕ)

abbrev Axis := Fin (2*K*K+1)
abbrev Cell := Axis K × Axis K

def size (V : Type*) [Fintype V] := 10^20 * (Fintype.card V+1)

variable (V : Type*) [Fintype V]

abbrev depth := bits (Cell (size V)) (size V)
abbrev Letter := Word (depth V)

end Grid
end QuantumXY
end


