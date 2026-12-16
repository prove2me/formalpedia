-- Prove2me | Definitions.hex_cb.hex_7d.Def_P02BResult
-- name    : P02BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:56:29.197326+00:00
-- url     : https://prove2.me/theorems/cb7d66cd-3bd6-5f19-9e4a-e1b43514e782
-- title:
--   Exact affine dimension of completable two-sided boundary labels — model
-- statement:
--   Every side has an incidence map, demand and exact connected-component partition. The two residual demands differ by opposite offsets at glued vertices; signs coincide over the binary field. The incidence graph keeps parallel edges and isolated vertices, and feasibility quantifies over actual flows in both original networks.
-- source:
--   P02, 20261206T132645Z.

module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
set_option Elab.async false

namespace BoundaryFlow
open Finset Module
abbrev F := ZMod 2
abbrev B (d : ℕ) := Fin d → F
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

def Parts (a b : E → V) (c : V → C) := Function.Surjective c ∧
  ∀ x y, c x=c y ↔ Relation.EqvGen (fun u v => ∃ i, a i=u ∧ b i=v) x y

noncomputable section
def push (d : ℕ) (a : E → V) : (E → B d) →ₗ[F] (V → B d) :=
  ∑ i : E, (LinearMap.single F (fun _ : V => B d) (a i)).comp (LinearMap.proj i)

def net (d : ℕ) (a b : E → V) := push d a - push d b

/-- Side graphs include isolated components. Distinct edges sharing the same
endpoints are retained as distinct elements of the edge type. -/
structure Side (I : Type) (d : ℕ) where
  edges : ℕ
  vertices : ℕ
  parts : ℕ
  a : Fin edges → Fin vertices
  b : Fin edges → Fin vertices
  c : Fin vertices → Fin parts
  exactParts : Parts a b c
  port : I → Fin vertices
  inj : Function.Injective port
  demand : Fin vertices → B d

variable {I : Type} [Fintype I] {d : ℕ}
/-- A tag z is feasible precisely if both original side networks carry flows
with the respective residual demands. The two offsets cancel at glued ports. -/
def Feasible (L R : Side I d) (z : I → B d) :=
  (∃ x, net d L.a L.b x = L.demand - push d L.port z) ∧
  (∃ y, net d R.a R.b y = R.demand + push d R.port z)

def left (L R : Side I d) (i : I) : Fin L.parts ⊕ Fin R.parts := .inl (L.c (L.port i))
def right (L R : Side I d) (i : I) : Fin L.parts ⊕ Fin R.parts := .inr (R.c (R.port i))
def rhs (L R : Side I d) := Sum.elim (push d L.c L.demand) (push d R.c R.demand)

def Formula := ∀ d e (L R : Side (Fin e) d) h (w : Fin L.parts ⊕ Fin R.parts → Fin h),
  Parts (left L R) (right L R) w →
    ((∃ z, Feasible L R z) ↔ push d w (rhs L R) = 0) ∧
    ∃ U : Submodule F (Fin e → B d), finrank F U = d*(e+h-(L.parts+R.parts)) ∧
      ∀ z, Feasible L R z → ∀ z', Feasible L R z' ↔ z'-z ∈ U
end
end BoundaryFlow


