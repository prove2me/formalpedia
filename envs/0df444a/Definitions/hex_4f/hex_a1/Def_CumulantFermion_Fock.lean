-- Prove2me | Definitions.hex_4f.hex_a1.Def_CumulantFermion_Fock
-- name    : CumulantFermion_Fock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:13.64549+00:00
-- url     : https://prove2.me/theorems/4fa1a6f7-8c57-569c-bf4d-a60a6d5d4c6f
-- title:
--   Fock space of the modes $\Omega$: $\psi_a$, $\psi_a^\dagger$, terms $P$ and $\Psi_P$, $H_0$, $V$, $Z$, $\langle\cdot\rangle_0$, time ordering, $E$ and the cumulant $E_c$ (15)
-- statement:
--   For a finite mode set $\Omega$ ($N=|\Omega|$), operators are complex $2^N\times2^N$ matrices on the occupation basis $\{0,1\}^N$; $\psi_a$ is the published Jordan–Wigner annihilation operator of the mode $a$ placed at position $e(a)$ by the fixed enumeration $e=$ `Fintype.equivFin Ω`, and $\psi_a^\dagger$ its adjoint. $H_0=\sum_{a,b}h_{ab}\psi_a^\dagger\psi_b$. A term $P$ has $m=m_P$ creation indices $P^+(1..m)$ and annihilation indices $P^-(1..m)$ (0-based), $\Psi_P=\big(\prod_j\psi^\dagger_{P^+(j)}\big)\big(\prod_j\psi_{P^-(j)}\big)$; `DistinctIdx P` says the entries of $P^+$ are pairwise distinct and so are those of $P^-$. For a finite family $P_p$ ($p\in\iota$, repeats allowed) with complex coefficients $v_p$, $V=\sum_pv_p\Psi_{P_p}$. `partFn β H` $=\mathrm{Tr}\,e^{-\beta H}$ ($Z$ for $H=H_0+V$, $Z_0$ for $H=H_0$), $\langle A\rangle_0=\mathrm{Tr}(Ae^{-\beta H_0})/Z_0$, $A(\tau)=e^{\tau H_0}Ae^{-\tau H_0}$. For terms $P_1..P_s$, times $\tau$ and a vertex set $B$, the time-ordered product $T(\prod_{i\in B}\Psi_{P_i}(\tau_i))$ orders the factors left to right by decreasing $\tau_i$ (ties: increasing index); $E(\{P_i,\tau_i\}_{i\in B})=\langle T(\cdots)\rangle_0$ and $E_c(\{P_i,\tau_i\}_{i\in B})=\sum_{\Pi}(-1)^{|\Pi|-1}(|\Pi|-1)!\prod_{B'\in\Pi}E(\{P_i,\tau_i\}_{i\in B'})$ over the set partitions $\Pi$ of $B$ (Eq. (15)).
--
--   **Formalization Note** The source fixes no order of the modes and leaves the time ordering at equal times open: any enumeration gives a unitarily equivalent CAR representation (traces, expectations and Green's functions do not depend on it); equal times form a null set in every integral, and pointwise identities are stated for pairwise distinct times. The bound $1\le m_P\le M$ is stated in each theorem.
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Section 2, Eq. (9), (10), (15), pp. 10–13

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_99.hex_10.Def_GaussTesting_annihilator

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- Operators on the fermionic Fock space of the finite mode set `Ω`: complex `2^N × 2^N` matrices
(`N = |Ω|`) indexed by occupation strings `Fin N → Fin 2` (`1` = occupied), the published
`FermiCap.Gaussian.Op N`.
Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, *Convergence of the Cumulant Expansion and
Polynomial-Time Algorithm for Weakly Interacting Fermions*, arXiv:2512.12010v2, Section 2, p. 10. -/
abbrev Op (Ω : Type) [Fintype Ω] := FermiCap.Gaussian.Op (Fintype.card Ω)

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The annihilation operator `ψ_a` of the mode `a ∈ Ω`: the published Jordan–Wigner operator
`GaussTesting.annihilator N j` of the mode `j = e a`, where `e = Fintype.equivFin Ω` is a fixed
enumeration of `Ω` (arXiv:2512.12010v2, Section 2, p. 10). The operators `ψ_a` satisfy the canonical
anticommutation relations `{ψ_a, ψ_b†} = δ_ab`, `{ψ_a, ψ_b} = 0`. -/
def ann (a : Ω) : Op Ω := GaussTesting.annihilator (Fintype.card Ω) (Fintype.equivFin Ω a)

/-- The creation operator `ψ_a† = (ψ_a)†`. -/
def cre (a : Ω) : Op Ω := (ann a)ᴴ

/-- The free Hamiltonian `H₀ = Σ_{a,b ∈ Ω} h_ab ψ_a† ψ_b` (arXiv:2512.12010v2, Eq. (9), p. 11). -/
def H0op (h : Matrix Ω Ω ℂ) : Op Ω := ∑ a, ∑ b, h a b • (cre a * ann b)

/-- An interaction term `P` (a multi-index): `m = m_P` creation indices `P⁺ = (P⁺(1),…,P⁺(m))` and
`m` annihilation indices `P⁻ = (P⁻(1),…,P⁻(m))`, 0-based (`Fin m`)
(arXiv:2512.12010v2, Section 2, p. 11). The source's standing bound `1 ≤ m_P ≤ M` is not built in;
every statement that needs it states it. -/
structure Term (Ω : Type) where
  /-- the number `m_P` of creation (equivalently annihilation) operators -/
  m : ℕ
  /-- the creation indices `P⁺(1), …, P⁺(m)` -/
  plus : Fin m → Ω
  /-- the annihilation indices `P⁻(1), …, P⁻(m)` -/
  minus : Fin m → Ω

/-- The indices within each of `P⁺` and `P⁻` are pairwise distinct. (When they are not, `Ψ_P = 0`.) -/
def Term.DistinctIdx (P : Term Ω) : Prop :=
  Function.Injective P.plus ∧ Function.Injective P.minus

/-- The normal-ordered product `Ψ_P = (Π_{j=1}^{m} ψ†_{P⁺(j)}) (Π_{j=1}^{m} ψ_{P⁻(j)})`, products
taken left to right in increasing `j` (arXiv:2512.12010v2, Section 2, p. 11). -/
def Psi (P : Term Ω) : Op Ω :=
  (List.ofFn (fun j => cre (P.plus j))).prod * (List.ofFn (fun j => ann (P.minus j))).prod

/-- The interaction potential `V = Σ_{p} v_p Ψ_{P_p}` of a finite family of terms `P : ι → Term Ω`
(the source's list `𝒫`; repeated entries allowed) with complex coefficients `v`
(arXiv:2512.12010v2, Section 2, p. 11). -/
def Vop {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) : Op Ω := ∑ p, v p • Psi (P p)

/-- The partition function `Tr e^{−βH}` of an operator `H` (matrix exponential). For `H = H₀ + V` it is
`Z`, for `H = H₀` it is `Z₀` (arXiv:2512.12010v2, Section 2, p. 11). -/
def partFn (β : ℝ) (H : Op Ω) : ℂ := (NormedSpace.exp (-(β : ℂ) • H)).trace

/-- The free thermal expectation `⟨A⟩₀ = Tr(A e^{−βH₀}) / Z₀` (arXiv:2512.12010v2, p. 12). -/
def expect0 (β : ℝ) (h : Matrix Ω Ω ℂ) (A : Op Ω) : ℂ :=
  (A * NormedSpace.exp (-(β : ℂ) • H0op h)).trace / partFn β (H0op h)

/-- The imaginary-time interaction picture `A(τ) = e^{τH₀} A e^{−τH₀}`
(arXiv:2512.12010v2, p. 11 and Eq. (74)). -/
def heis (h : Matrix Ω Ω ℂ) (τ : ℝ) (A : Op Ω) : Op Ω :=
  NormedSpace.exp ((τ : ℂ) • H0op h) * A * NormedSpace.exp (-(τ : ℂ) • H0op h)

/-- The time-ordered product `T(Π_{i ∈ B} Ψ_{P_i}(τ_i))` over a set `B` of vertices: the factors
`Ψ_{P_i}(τ_i)`, `i ∈ B`, ordered left to right by decreasing `τ_i` (arXiv:2512.12010v2, p. 11).
**Formalization Note.** The source leaves the order at equal times open; here ties keep increasing
vertex order (a stable sort). Pointwise statements are made for pairwise distinct times. -/
def timeOrdered {s : ℕ} (h : Matrix Ω Ω ℂ) (Q : Fin s → Term Ω) (τ : Fin s → ℝ)
    (B : Finset (Fin s)) : Op Ω :=
  (((List.finRange s).filter (fun i => decide (i ∈ B))).mergeSort
      (fun i j => decide (τ j ≤ τ i))).map (fun i => heis h (τ i) (Psi (Q i))) |>.prod

/-- The time-ordered correlator of the sub-family `B`:
`E({P_i, τ_i}_{i ∈ B}) = ⟨T(Π_{i∈B} Ψ_{P_i}(τ_i))⟩₀` (arXiv:2512.12010v2, p. 12);
`B = univ` gives `E({P_i, τ_i}_{i ∈ [s]})`. -/
def Emom {s : ℕ} (β : ℝ) (h : Matrix Ω Ω ℂ) (Q : Fin s → Term Ω) (τ : Fin s → ℝ)
    (B : Finset (Fin s)) : ℂ :=
  expect0 β h (timeOrdered h Q τ B)

/-- The cumulant function of the sub-family `B`, Eq. (15)/(72):
`E_c({P_i, τ_i}_{i ∈ B}) = Σ_{Π ∈ 𝒫_B} (−1)^{|Π|−1} (|Π|−1)! Π_{B' ∈ Π} E({P_i, τ_i}_{i ∈ B'})`,
the sum over set partitions `Π` of `B` (arXiv:2512.12010v2, Eq. (15), p. 13). Only nonempty `B` is
used. -/
def Ecum {s : ℕ} (β : ℝ) (h : Matrix Ω Ω ℂ) (Q : Fin s → Term Ω) (τ : Fin s → ℝ)
    (B : Finset (Fin s)) : ℂ :=
  ∑ part : Finpartition B,
    (-1 : ℂ) ^ (part.parts.card - 1) * ((part.parts.card - 1).factorial : ℂ) *
      ∏ B' ∈ part.parts, Emom β h Q τ B'

end CumulantFermion


