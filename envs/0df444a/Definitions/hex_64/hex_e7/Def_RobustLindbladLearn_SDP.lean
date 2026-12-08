-- Prove2me | Definitions.hex_64.hex_e7.Def_RobustLindbladLearn_SDP
-- name    : RobustLindbladLearn_SDP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:33:30.635302+00:00
-- url     : https://prove2.me/theorems/64e7c7d6-1860-574f-ab70-429c0b1676a1
-- title:
--   The local coefficient 1-norm projection SDP (47), A(X) (62), additive-ξ solutions
-- statement:
--   A point (h̃, X) of (47): real Hamiltonian variables and local blocks X^e on P°_e for |e| ≤ k; r_k = 4^k − 1; A(X) (62); feasibility (h̃ on P°_{≤k}, X^e ⪰ 0, Σ_{e∋j}Tr X^e ≤ r_k ᾱ); the objective ‖(2(h̃ − ĥ), A(X) − Ĝ)‖_{loc,1}; its optimal value; additive-ξ solutions; the output generator L_{h̃,A(X)}.
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, eq. (47), p. 35; eqs. (62), (64), pp. 60–62

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# The local coefficient one-norm projection SDP (47)

Möbus, Bergamaschi, Stilck França, Rouzé, arXiv:2606.23652v2, eq. (47) (p. 35), the embedding
`A(X)` (62) and the epigraph form (64) (pp. 60–61), the output generator (p. 62).

A point of the program consists of real Hamiltonian variables `h̃_P` (`P ∈ P°_{≤k}`) and local
blocks `X^e ∈ ℂ^{P°_e × P°_e}` for every region `e` with `|e| ≤ k`.
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {n : ℕ}

/-- A point `(h̃, X)` of the program (47). -/
structure SDPPoint (n : ℕ) where
  /-- Hamiltonian variables `h̃_P` -/
  h : Pauli n → ℝ
  /-- local blocks `X^e_{P,Q}` (only entries on `P°_e × P°_e` are used) -/
  X : Finset (Fin n) → Pauli n → Pauli n → ℂ

/-- `r_k = 4^k − 1` (p. 35). -/
def rk (k : ℕ) : ℝ := 4 ^ k - 1

/-- The embedded sum of local blocks `A(X)_{P,Q} = Σ_e ι_e(X^e)_{P,Q}`, eq. (62):
`ι_e(X^e)_{P,Q} = X^e_{P,Q}` if `P, Q ∈ P°_e`, and `0` otherwise. -/
def Amap (k : ℕ) (pt : SDPPoint n) (P Q : Pauli n) : ℂ :=
  ∑ e ∈ regions n k, if P ∈ paulisOnNI e ∧ Q ∈ paulisOnNI e then pt.X e P Q else 0

/-- The coefficient array `(h̃, A(X))` of a point. -/
def SDPPoint.coeffs (k : ℕ) (pt : SDPPoint n) : CoeffArray n :=
  (fun P => ((pt.h P : ℝ) : ℂ), Amap k pt)

/-- Feasibility in (47): `h̃` lives on `P°_{≤k}`, every block `X^e` (on `P°_e`) is positive
semidefinite, and `Σ_{e ∋ j} Tr(X^e) ≤ r_k ᾱ` for every site `j`. -/
def SDPPoint.Feasible (k : ℕ) (abar : ℝ) (pt : SDPPoint n) : Prop :=
  (∀ P, P ∉ hIdx n k → pt.h P = 0) ∧
  (∀ e ∈ regions n k, (Matrix.of fun (P Q : paulisOnNI e) => pt.X e P.1 Q.1).PosSemidef) ∧
  ∀ j : Fin n, (∑ e ∈ (regions n k).filter (fun e => j ∈ e),
    ∑ P ∈ paulisOnNI e, (pt.X e P P).re) ≤ rk k * abar

/-- The objective of (47): `‖(2(h̃ − ĥ), A(X) − Ĝ)‖_{loc,1}`. -/
def sdpObj (k : ℕ) (xh : CoeffArray n) (pt : SDPPoint n) : ℝ :=
  locNorm k (dblH (pt.coeffs k - xh))

/-- The optimal value of (47) (the infimum of a nonempty set of nonnegative reals). -/
def sdpOpt (k : ℕ) (abar : ℝ) (xh : CoeffArray n) : ℝ :=
  sInf {t : ℝ | ∃ pt : SDPPoint n, pt.Feasible k abar ∧ sdpObj k xh pt = t}

/-- An additive-`ξ` solution of (47): feasible with objective at most `ξ` above the optimum. -/
def IsAddSol (k : ℕ) (abar ξ : ℝ) (xh : CoeffArray n) (pt : SDPPoint n) : Prop :=
  pt.Feasible k abar ∧ sdpObj k xh pt ≤ sdpOpt k abar xh + ξ

/-- The generator `L_{h̃, A(X)}` of a point (p. 62: jump operators from the spectral
decompositions of the blocks). -/
def SDPPoint.gen (k : ℕ) (pt : SDPPoint n) : SOp n := genHG (pt.coeffs k)

end RobustLindbladLearn


