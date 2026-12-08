-- Prove2me | Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient
-- name    : OneBitRenyi_Quotient
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:42.108222+00:00
-- url     : https://prove2.me/theorems/48ececfc-ad41-56d7-af32-d14dfd5855b2
-- title:
--   The Bell quotient: $\mu(s,t)=s^{-1}t$, $T=S^{-1}S$, $n_g$, $q$, $U$, $D_q$, $R_\pi$, $B_\pi$, $P_S$, $\tilde Z_\pi$, and the fibre profile $q_{r,K}$
-- statement:
--   Let $G$ be a group and $S\subset G$ finite, $K=|S|$. Set $\mu(s,t)=s^{-1}t$, $T=S^{-1}S$, $n_g=|\mu^{-1}(g)|$, $q_g=n_g/K^2$, $u_g=n_g^{-1/2}\sum_{\mu(s,t)=g}|s,t\rangle$, $U|g\rangle=u_g$ (Eqs. (27)–(28)). For $\pi:G\to O(m)$,
--
--   $$
--   D_q=\mathrm{diag}(q),\quad (R_\pi)_{g,h}=\tfrac1m\mathrm{Tr}\,\pi(h^{-1}g),\quad B_\pi=D_q^{1/2}R_\pi D_q^{1/2},\quad P_S|s\rangle=|s^{-1}\rangle,\quad \tilde Z_\pi=(P_S\otimes P_S)Z_{\Phi_\pi}(P_S\otimes P_S)^* .
--   $$
--
--   A real correlation matrix is real, positive semidefinite, with unit diagonal. For $G_{r,d}$ with $K=2rd$,
--
--   $$
--   q_{r,K}=\Big(\tfrac1K,\big(\tfrac{2}{K^2}\big)^{\times(r-1)K^2/(2r)},\big(\tfrac1{K^2}\big)^{\times(K^2/r-K)}\Big)\qquad\text{(Eq. (43))}.
--   $$
--
--   **Formalization Note** $U$ is a matrix with rows $S\times S$ and columns $T$. $q_{r,K}$ is a list of reals indexed by its positions. Its repetition counts are the natural numbers $2r(r-1)d^2=(r-1)K^2/(2r)$ and $2rd(2d-1)=K^2/r-K$.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Section 4.2, pp. 11–12, Eqs. (27)–(29); Corollary 4.5, p. 15, Eq. (43)

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model

open Matrix
open scoped ComplexOrder

/-!
# The Bell quotient: `μ`, `T = S⁻¹S`, `n_g`, `q`, `U`, `D_q`, `R_π`, `B_π`, `P_S`, `Z̃_π`,
# and the fibre profile `q_{r,K}`

arXiv:2609.18747v1, Section 4.2, pp. 11–12, Eqs. (27)–(29); Corollary 4.5, p. 15, Eq. (43).

`G` is a discrete group and `S ⊂ G` a finite branch set (`S = S⁻¹`, `K = |S|`, hypotheses of the
statements). `μ(s,t) = s⁻¹t`, `T = S⁻¹S = μ(S × S)`, `n_g = |μ⁻¹(g)|`, `q_g = n_g/K²`,
`u_g = n_g^{-1/2} Σ_{μ(s,t)=g} |s,t⟩`, `U|g⟩ = u_g` (a matrix with rows `S × S`, columns `T`),
`D_q = diag(q)`, `(R_π)_{g,h} = (1/m) Tr π(h⁻¹g)`, `B_π = D_q^{1/2} R_π D_q^{1/2}`, `P_S|s⟩ = |s⁻¹⟩`,
`Z̃_π = (P_S ⊗ P_S) Z_{Φ_π} (P_S ⊗ P_S)*`. A real correlation matrix is a real positive semidefinite
matrix with unit diagonal.
-/

namespace OneBitRenyi

noncomputable section

/-- The relative-operation map `μ(s,t) = s⁻¹t` (Eq. (27)). -/
def mu {Γ : Type*} [Group Γ] (p : Γ × Γ) : Γ := p.1⁻¹ * p.2

/-- `T = S⁻¹S = μ(S × S)` (Eq. (27)). -/
def Tset {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) : Finset Γ := (S ×ˢ S).image mu

/-- The fibre `μ⁻¹(g) ⊆ S × S`. -/
def fibre {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) (g : Γ) : Finset (Γ × Γ) :=
  (S ×ˢ S).filter fun p => mu p = g

/-- `n_g = |μ⁻¹(g)|` (Eq. (27)). -/
def nfib {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) (g : Γ) : ℕ := (fibre S g).card

/-- `q_g = n_g / K²`, `K = |S|` (Eq. (28)). -/
def qv {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) (g : Tset S) : ℝ :=
  (nfib S g : ℝ) / (S.card : ℝ) ^ 2

/-- `U : C^T → C^S ⊗ C^S`, `U|g⟩ = u_g = n_g^{-1/2} Σ_{μ(s,t)=g} |s,t⟩` (Eq. (28)). -/
def Umat {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) : Matrix (S × S) (Tset S) ℂ :=
  Matrix.of fun st g =>
    if mu ((st.1 : Γ), (st.2 : Γ)) = g then (((Real.sqrt (nfib S g) : ℝ) : ℂ))⁻¹ else 0

/-- `D_q = diag(q)`. -/
def Dq {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) : Matrix (Tset S) (Tset S) ℝ :=
  Matrix.diagonal (qv S)

/-- `(R_π)_{g,h} = (1/m) Tr π(h⁻¹g)` (Proposition 4.3). -/
def Rmat {Γ : Type*} [Group Γ] [DecidableEq Γ] {m : ℕ} (S : Finset Γ)
    (π : Γ → Matrix (Fin m) (Fin m) ℝ) : Matrix (Tset S) (Tset S) ℝ :=
  Matrix.of fun g h => (m : ℝ)⁻¹ * (π ((h : Γ)⁻¹ * (g : Γ))).trace

/-- `B_π = D_q^{1/2} R_π D_q^{1/2}` (Proposition 4.3). -/
def Bmat {Γ : Type*} [Group Γ] [DecidableEq Γ] {m : ℕ} (S : Finset Γ)
    (π : Γ → Matrix (Fin m) (Fin m) ℝ) : Matrix (Tset S) (Tset S) ℝ :=
  Matrix.diagonal (fun g => Real.sqrt (qv S g)) * Rmat S π *
    Matrix.diagonal (fun g => Real.sqrt (qv S g))

/-- `P_S|s⟩ = |s⁻¹⟩` (Proposition 4.3): the column of `s` has its `1` in the row of `s⁻¹`. -/
def PS {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) : Matrix S S ℂ :=
  Matrix.of fun s' s => if (s' : Γ) = (s : Γ)⁻¹ then 1 else 0

/-- `Z̃_π = (P_S ⊗ P_S) Z_{Φ_π} (P_S ⊗ P_S)*` (Eq. (29)). -/
def Ztilde {Γ : Type*} [Group Γ] [DecidableEq Γ] {m : ℕ} (S : Finset Γ)
    (π : Γ → Matrix (Fin m) (Fin m) ℝ) : Matrix (S × S) (S × S) ℂ :=
  Matrix.kronecker (PS S) (PS S) * Zmat (chanRep S π) * (Matrix.kronecker (PS S) (PS S))ᴴ

/-- A real correlation matrix: real positive semidefinite with unit diagonal. -/
def IsCorrelation {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) : Prop :=
  R.PosSemidef ∧ ∀ i, R i i = 1

/-- The list `(1/K, (2/K²)^{×(r−1)K²/(2r)}, (1/K²)^{×(K²/r−K)})` with `K = 2rd` (Eq. (43)); the
repetition counts are written as the natural numbers `(r−1)K²/(2r) = 2r(r−1)d²` and
`K²/r − K = 2rd(2d−1)`. -/
def qrKList (r d : ℕ) : List ℝ :=
  [1 / (2 * r * d : ℝ)] ++ List.replicate (2 * r * (r - 1) * d ^ 2) (2 / (2 * r * d : ℝ) ^ 2) ++
    List.replicate (2 * r * d * (2 * d - 1)) (1 / (2 * r * d : ℝ) ^ 2)

/-- The fibre-weight probability vector `q_{r,K}` (Eq. (43)), indexed by the positions of the list. -/
def qrK (r d : ℕ) : Fin (qrKList r d).length → ℝ := fun i => (qrKList r d).get i

end

end OneBitRenyi


