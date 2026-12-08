-- Prove2me | Definitions.hex_cd.hex_0e.Def_FactoredSpaceModels_BayesianNetwork
-- name    : FactoredSpaceModels_BayesianNetwork
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-08T14:45:41.067204+00:00
-- url     : https://prove2.me/theorems/cd0ebb8b-219c-56ab-86d1-f6302f12ac84
-- title:
--   Bayesian networks, node sets, and d-separation
-- statement:
--   Let $G$ be a directed acyclic graph on a finite set of nodes $V$ with value spaces $\mathrm{Val}_v$. The parents of $v$ are the nodes with an edge into $v$. A node $u$ is an ancestor of $v$ if there is a directed path of positive length from $u$ to $v$.
--
--   For $A,B,C\subseteq V$, write $X_A=(X_v)_{v\in A}$. Under a distribution $P$, the statement $X_A\perp^P X_B\mid X_C$ means that the two groups of random variables are independent given the third. The sets may overlap.
--
--   The sets $A$ and $B$ are d-separated given $C$ if every path between them is blocked. A path is blocked when an endpoint belongs to $C$, an interior non-collider belongs to $C$, or an interior collider has neither itself nor any descendant in $C$.
-- source:
--   https://arxiv.org/html/2412.02579v2 (§§2 and 5, node sets and d-separation)

import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

namespace FactoredSpaceModels.BayesianNetwork

open Classical Finset

variable {V : Type*} [Fintype V]

abbrev ValProd (Val : V → Type*) : FactoredSpace V := ⟨Val⟩

variable {Val : V → Type*}

def CondIndepSets {Obs : Type*} (P : PMF Obs)
    (X : ∀ v : V, Obs → Val v) (A B C : Finset V) : Prop :=
  CondIndep P
    (fun x (v : {v // v ∈ A}) => X v x)
    (fun x (v : {v // v ∈ B}) => X v x)
    (fun x (v : {v // v ∈ C}) => X v x)

noncomputable def paG (E : V → V → Prop) (v : V) : Finset V :=
  Finset.univ.filter (fun u => E u v)

def IsAncestor (E : V → V → Prop) (v₁ v₂ : V) : Prop := Relation.TransGen E v₁ v₂

def Acyclic (E : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen E v v

structure DAG (V : Type*) where
  edge : V → V → Prop
  Val : V → Type*
  acyclic : Acyclic edge

def DescOrSelfIn (E : V → V → Prop) (S : Finset V) (w₀ : V) : Prop :=
  w₀ ∈ S ∨ ∃ d ∈ S, Relation.TransGen E w₀ d

def IsPath (E : V → V → Prop) (a b : V) (p : List V) : Prop :=
  p ≠ [] ∧ p.head? = some a ∧ p.getLast? = some b ∧
    List.IsChain (fun x y => E x y ∨ E y x) p

def IsCollider (E : V → V → Prop) (x w y : V) : Prop := E x w ∧ E y w

def PathBlocked (E : V → V → Prop) (V₃ : Finset V) (p : List V) : Prop :=
  ∃ (l : List V) (x w y : V) (r : List V), p = l ++ x :: w :: y :: r ∧
    ((¬ IsCollider E x w y ∧ w ∈ V₃) ∨
      (IsCollider E x w y ∧ ¬ DescOrSelfIn E V₃ w))

def DSeparated (E : V → V → Prop) (V₁ V₂ V₃ : Finset V) : Prop :=
  ∀ a ∈ V₁, a ∉ V₃ → ∀ b ∈ V₂, b ∉ V₃ →
    ∀ p : List V, IsPath E a b p → PathBlocked E V₃ p

end FactoredSpaceModels.BayesianNetwork


