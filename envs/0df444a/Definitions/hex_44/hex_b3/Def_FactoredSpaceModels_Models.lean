-- Prove2me | Definitions.hex_44.hex_b3.Def_FactoredSpaceModels_Models
-- name    : FactoredSpaceModels_Models
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-08T14:46:18.724383+00:00
-- url     : https://prove2.me/theorems/44b3144d-d1a4-5f3d-945e-bb475a007190
-- title:
--   Factored space models and perfect maps
-- statement:
--   A factored space model $\mathcal M=(\Omega,O)$ consists of a factored space $\Omega$ and a random variable $O\colon\Omega\to\mathrm{Obs}$. It is a **factored space model of $P$** if there is a distribution $P^\Omega$ that factorizes over $\Omega$ and satisfies $P^\Omega(O=o)=P(o)$ for all $o\in\mathrm{Obs}$.
--
--   Suppose $O=(X_v)_{v\in V}$ and $P$ is a distribution on the joint value space. Then $\mathcal M$ is a **perfect map of $P$ with regard to $X$** if it is a factored space model of $P$ and, for all $A,B,C\subseteq V$, the observed coordinates in $A$ and $B$ are independent given those in $C$ under $P$ if and only if $X_A$ and $X_B$ are structurally independent given $X_C$ in $\Omega$. The three sets may overlap.
-- source:
--   https://arxiv.org/html/2412.02579v2 (Definitions 4.4 and 5.7)

import Definitions.hex_cd.hex_0e.Def_FactoredSpaceModels_BayesianNetwork

namespace FactoredSpaceModels

open Classical

universe u v w

structure FactoredSpaceModel (I : Type u) (Obs : Type w) where
  space : FactoredSpace.{u, v} I
  O : space → Obs

namespace FactoredSpaceModel

variable {I Obs : Type*} [Fintype I] [DecidableEq I]
variable (M : FactoredSpaceModel I Obs) [∀ i, Fintype (M.space.Factor i)]

def IsModelOf (P : PMF Obs) : Prop :=
  ∃ Q : PMF M.space, Factorizes Q ∧ Q.map M.O = P

open BayesianNetwork

variable {V : Type*} [Fintype V] {Val : V → Type*} [∀ v, Fintype (Val v)]

/-- A perfect map of `P` with regard to `X` models `P` via these observables and
captures exactly their conditional independences by structural independence. -/
def IsPerfectMapOf {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FactoredSpaceModel κ (ValProd Val))
    [∀ k, Fintype (M.space.Factor k)] (P : PMF (ValProd Val))
    (X : ∀ v : V, M.space → Val v) : Prop :=
  M.IsModelOf P ∧ (∀ ω v, M.O ω v = X v ω) ∧
  ∀ A B C : Finset V,
    (CondIndepSets (V := V) (Val := Val) P (fun v x => x v) A B C ↔
      StructIndep
        (fun ω (v : {v // v ∈ A}) => X v ω)
        (fun ω (v : {v // v ∈ B}) => X v ω)
        (fun ω (v : {v // v ∈ C}) => X v ω))

end FactoredSpaceModel

end FactoredSpaceModels


