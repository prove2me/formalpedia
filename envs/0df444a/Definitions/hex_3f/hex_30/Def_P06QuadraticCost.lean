-- Prove2me | Definitions.hex_3f.hex_30.Def_P06QuadraticCost
-- name    : P06QuadraticCost
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:06:29.547094+00:00
-- url     : https://prove2.me/theorems/3f305cc5-8734-5c28-b0f9-e53d0f30ab98
-- title:
--   Homogeneous binary quadratic and arithmetic-circuit cost model
-- statement:
--   Formal homogeneous quadratic polynomials over F₂, their bilinear polarization, the radical and split-zero-subspace predicate. Arithmetic circuits use free field constants, variables, addition and scalar gates; multiplication gates, including squares, are counted. Both formula trees and acyclic shared traces are represented.
-- source:
--   P06 homogeneous-quadratic auxiliary research record, 2026-12-14; independently formalized.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace ChainCertificateSize
noncomputable section
open scoped BigOperators
abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F
inductive Circuit (σ : Type*)
  | zero
  | one
  | var (x : σ)
  | add (a b : Circuit σ)
  | mul (a b : Circuit σ)
def value {σ : Type*} : Circuit σ → P σ
  | .zero => 0
  | .one => 1
  | .var x => MvPolynomial.X x
  | .add a b => value a + value b
  | .mul a b => value a * value b
noncomputable def sumCircuit {σ : Type*} : (n : ℕ) → (Fin n → Circuit σ) → Circuit σ
  | 0, _ => .zero
  | n + 1, f => .add (f 0) (sumCircuit n (fun i => f i.succ))
end
end ChainCertificateSize

namespace QuadraticCircuitTrace
noncomputable section
abbrev F := ZMod 2
abbrev Poly (σ : Type*) := MvPolynomial σ F
inductive Gate (σ : Type*) where
  | constant (c : F)
  | input (x : σ)
  | add (left right : ℕ)
  | scale (c : F) (input : ℕ)
  | multiply (left right : ℕ)
def Gate.isMultiply {σ : Type*} : Gate σ → Bool
  | .multiply _ _ => true
  | _ => false
def Valid {σ : Type*} (n : ℕ) (gates : ℕ → Gate σ) (values : ℕ → Poly σ) : Prop :=
  ∀ i, i < n → match gates i with
    | .constant c => values i = MvPolynomial.C c
    | .input x => values i = MvPolynomial.X x
    | .add j k => j < i ∧ k < i ∧ values i = values j + values k
    | .scale c j => j < i ∧ values i = MvPolynomial.C c * values j
    | .multiply j k => j < i ∧ k < i ∧ values i = values j * values k
def multiplicationGates {σ : Type*} (n : ℕ) (gates : ℕ → Gate σ) : Finset ℕ :=
  (Finset.range n).filter (fun i => (gates i).isMultiply)
end
end QuadraticCircuitTrace

namespace QuadraticCircuitSize
open ChainCertificateSize
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
def mulCount : Circuit σ → ℕ
  | .zero => 0
  | .one => 0
  | .var _ => 0
  | .add a b => mulCount a + mulCount b
  | .mul a b => 1 + mulCount a + mulCount b
end QuadraticCircuitSize

namespace QuadraticPolarCircuit
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
def IsPolarMap (q : MvPolynomial σ (ZMod 2))
    (B : (σ → ZMod 2) →ₗ[ZMod 2] ((σ → ZMod 2) →ₗ[ZMod 2] ZMod 2)) : Prop :=
  ∀ x y, B x y = MvPolynomial.eval (x + y) q +
    MvPolynomial.eval x q + MvPolynomial.eval y q
end QuadraticPolarCircuit

namespace QuadraticLagrangian
noncomputable section
abbrev F := ZMod 2
abbrev V (σ : Type*) := σ → F
abbrev Bilin (σ : Type*) := LinearMap.BilinForm F (V σ)
def SplitModuloRadical {σ : Type*} [Fintype σ]
    (q : MvPolynomial σ F) (B : Bilin σ) (m : ℕ) : Prop :=
  ∃ W : Submodule F (V σ), B.ker ≤ W ∧
    Module.finrank F ((V σ) ⧸ W) = m ∧
    ∀ x ∈ W, MvPolynomial.eval x q = 0
def RadicalVanish {σ : Type*} (q : MvPolynomial σ F) (B : Bilin σ) : Prop :=
  ∀ v ∈ B.ker, MvPolynomial.eval v q = 0
def ExactCost {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ F) (k : ℕ) : Prop :=
  (∃ c : ChainCertificateSize.Circuit σ,
    ChainCertificateSize.value c = q ∧ QuadraticCircuitSize.mulCount c = k) ∧
  (∀ N gates values, QuadraticCircuitTrace.Valid N gates values →
    ∀ i, i < N → values i = q →
      k ≤ (QuadraticCircuitTrace.multiplicationGates N gates).card)
end
end QuadraticLagrangian


