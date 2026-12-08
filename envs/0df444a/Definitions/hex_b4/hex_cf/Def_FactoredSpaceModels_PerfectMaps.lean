-- Prove2me | Definitions.hex_b4.hex_cf.Def_FactoredSpaceModels_PerfectMaps
-- name    : FactoredSpaceModels_PerfectMaps
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-08T14:46:59.332641+00:00
-- url     : https://prove2.me/theorems/b4cf0478-562f-503e-b636-0f9fc2096343
-- title:
--   Directed acyclic graphs as perfect maps
-- statement:
--   Let $G$ be a directed acyclic graph on $V$ with value spaces $\mathrm{Val}_v$. The factored space model constructed from $G$ has one factor $\Omega_{(v,a)}=\mathrm{Val}_v$ for each node $v$ and each configuration $a$ of its parents. Its node variables are defined recursively by $X_v(\omega)=\omega_{(v,X_{\mathrm{pa}(v)}(\omega))}$, and its observation is $X=(X_v)_{v\in V}$.
--
--   The DAG $G$ is a **perfect map** of a distribution $P$ on the joint value space if, for all sets of nodes $A,B,C\subseteq V$, the sets $A$ and $B$ are d-separated given $C$ in $G$ if and only if the observed coordinates in $A$ and $B$ are independent given those in $C$ under $P$. The node sets may overlap. An endpoint in the conditioning set blocks a path.
-- source:
--   https://arxiv.org/html/2412.02579v2#S5.SS2 (graph construction and Definition 5.7)

import Definitions.hex_44.hex_b3.Def_FactoredSpaceModels_Models

namespace FactoredSpaceModels.BayesianNetwork.DAG

open Classical Finset

variable {V : Type*} [Fintype V]

def IsAncestor (G : DAG V) (u v : V) : Prop :=
  BayesianNetwork.IsAncestor G.edge u v

noncomputable abbrev parents (G : DAG V) (v : V) : Finset V := paG G.edge v

variable (G : DAG V) [∀ v, Fintype (G.Val v)]

abbrev Index := Σ v : V, ((u : ↥(G.parents v)) → G.Val u)

abbrev latentSpace : FactoredSpace G.Index := ⟨fun i => G.Val i.1⟩

abbrev valueSpace : FactoredSpace V := ⟨G.Val⟩

noncomputable def node (v : V) (ω : G.latentSpace) : G.Val v :=
  have wf : WellFounded G.IsAncestor := by
    have : Std.Irrefl (Relation.TransGen G.edge) := ⟨G.acyclic⟩
    exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.edge)
  wf.fix (fun v parentValue =>
    ω ⟨v, fun u => parentValue u.1 (Relation.TransGen.single (by
      simpa [parents, paG] using u.property))⟩) v

noncomputable def observe (ω : G.latentSpace) : G.valueSpace :=
  fun v => G.node v ω

noncomputable abbrev toFactoredSpaceModel : FactoredSpaceModel G.Index G.valueSpace :=
  ⟨G.latentSpace, G.observe⟩

def DSeparated (G : DAG V) (A B C : Finset V) : Prop := BayesianNetwork.DSeparated G.edge A B C

def IsPerfectMapDAGFor (P : PMF G.valueSpace) (X : ∀ v, G.valueSpace → G.Val v) : Prop :=
  ∀ A B C : Finset V, G.DSeparated A B C ↔ CondIndepSets P X A B C

def IsPerfectMapOf (P : PMF G.valueSpace) : Prop :=
  G.IsPerfectMapDAGFor P (fun v x => x v)

def IsPerfectMapOn {Val : V → Type*} (G : DAG V) (P : PMF (ValProd Val)) : Prop :=
  G.Val = Val ∧ ∀ A B C : Finset V,
    G.DSeparated A B C ↔ CondIndepSets P (fun v x => x v) A B C

end FactoredSpaceModels.BayesianNetwork.DAG


