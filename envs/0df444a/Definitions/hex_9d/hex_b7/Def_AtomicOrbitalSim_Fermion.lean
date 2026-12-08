-- Prove2me | Definitions.hex_9d.hex_b7.Def_AtomicOrbitalSim_Fermion
-- name    : AtomicOrbitalSim_Fermion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:30.5268+00:00
-- url     : https://prove2.me/theorems/9db734d6-fb8b-5573-a06f-feb33f89bbfa
-- title:
--   CAR families, $T_{pq}$, $S_{pq}$, the terms $H_\gamma$, the nested commutator $W^{(k)}$ (Eq. (20)) and Lemma 11-type row sums
-- statement:
--   Operators on a finite-dimensional complex space are complex matrices over a finite index type; $a^\dagger$ is the conjugate transpose.
--
--   - **CAR family** $a_1,\dots,a_N$: $a_pa_q^\dagger+a_q^\dagger a_p=\delta_{pq}\mathbb 1$ and $a_pa_q+a_qa_p=0$.
--   - $T_{pq}=a_p^\dagger a_q+a_q^\dagger a_p$ ($p\ne q$), $T_{pp}=a_p^\dagger a_p$, $S_{pq}=a_p^\dagger a_q-a_q^\dagger a_p$.
--   - A factor code $(\mathrm{true},p,q)\mapsto T_{pq}$, $(\mathrm{false},p,q)\mapsto S_{pq}$.
--   - Terms $H_\gamma\in\{h_{pq}T_{pq}\}_{pq}\cup\{|h'_{pqrs}|T_{pq}T_{rs}\}_{pqrs}$ over ordered pairs and quadruples.
--   - The nested commutator $W^{(k)}=\sum_{\gamma_0,\dots,\gamma_k}[H_{\gamma_k},[H_{\gamma_{k-1}},\dots[H_{\gamma_1},H_{\gamma_0}]]]$ (Eq. (20)).
--   - **Row sums**: $\sum_q|h_{pq}|\le Cg_d(N)$ for all $p$, $\sum_p|h_{pq}|\le Cg_d(N)$ for all $q$, and for each of the four index positions of $h'$ the sum of $|h'_{pqrs}|$ over the other three indices is $\le Cg_d(N)$.
--
--   **Formalization Note** $W^{(k)}$ is computed by the recursion $W^{(0)}=\sum_\gamma H_\gamma$, $W^{(k+1)}=\sum_\gamma[H_\gamma,W^{(k)}]$, which equals the nested sum by bilinearity of the commutator.
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, p. 2 and Eqs. (19)-(21), pp. 15-16

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open Matrix

/-!
Fermionic operators `a_p`, `T_pq`, `S_pq`, the terms `H_γ` and the nested commutator `W^{(k)}`
(Günther, Harrow, arXiv:2610.00950v1, p. 2 and pp. 15-16, Eqs. (20)-(21)).

Operators on a finite-dimensional complex Hilbert space are complex matrices indexed by a finite
type `ι`; `a†` is the conjugate transpose.
-/

namespace AtomicOrbitalSim

/-- A family of annihilation operators `a_1, …, a_N` satisfying the canonical anticommutation
relations: `a_p a_q† + a_q† a_p = δ_pq 𝟙` and `a_p a_q + a_q a_p = 0` (p. 2; e.g. the
Jordan-Wigner representation on `(ℂ²)^{⊗N}`). -/
def IsCARFamily {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Fin N → Matrix ι ι ℂ) :
    Prop :=
  (∀ p q : Fin N, a p * (a q)ᴴ + (a q)ᴴ * a p = if p = q then (1 : Matrix ι ι ℂ) else 0) ∧
  (∀ p q : Fin N, a p * a q + a q * a p = 0)

/-- `T_pq = a†_p a_q + a†_q a_p` for `p ≠ q` and `T_pp = a†_p a_p` (p. 2). -/
def opT {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Fin N → Matrix ι ι ℂ)
    (p q : Fin N) : Matrix ι ι ℂ :=
  if p = q then (a p)ᴴ * a p else (a p)ᴴ * a q + (a q)ᴴ * a p

/-- `S_pq = a†_p a_q − a†_q a_p` (p. 16). -/
def opS {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Fin N → Matrix ι ι ℂ)
    (p q : Fin N) : Matrix ι ι ℂ :=
  (a p)ᴴ * a q - (a q)ᴴ * a p

/-- A factor `W_{pq} ∈ {T_pq} ∪ {S_pq}` of Lemma 16, coded as `(true, p, q) ↦ T_pq` and
`(false, p, q) ↦ S_pq`. -/
def factorOp {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Fin N → Matrix ι ι ℂ) :
    Bool × Fin N × Fin N → Matrix ι ι ℂ
  | (true, p, q) => opT a p q
  | (false, p, q) => opS a p q

/-- The terms `H_γ ∈ {h_pq T_pq}_{pq} ∪ {|h'_pqrs| T_pq T_rs}_{pqrs}` of the decomposition used in the
proof of Theorem 7 (p. 15), `γ` ranging over ordered pairs `(p, q)` and ordered quadruples
`(p, q, r, s)` of orbital indices. -/
noncomputable def hamTerm {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin N → Matrix ι ι ℂ) (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) :
    (Fin N × Fin N) ⊕ ((Fin N × Fin N) × (Fin N × Fin N)) → Matrix ι ι ℂ
  | Sum.inl (p, q) => ((h p q : ℝ) : ℂ) • opT a p q
  | Sum.inr ((p, q), (r, s)) => ((|h' p q r s| : ℝ) : ℂ) • (opT a p q * opT a r s)

/-- The nested commutator Eq. (20), p. 15:
`W^{(k)} = Σ_{γ_0, …, γ_k} [H_{γ_k}, [H_{γ_{k−1}}, … [H_{γ_1}, H_{γ_0}]]]`. By bilinearity of the
commutator it is computed recursively: `W^{(0)} = Σ_γ H_γ` and `W^{(k+1)} = Σ_γ [H_γ, W^{(k)}]`. -/
noncomputable def nestedComm {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin N → Matrix ι ι ℂ) (h : Fin N → Fin N → ℝ)
    (h' : Fin N → Fin N → Fin N → Fin N → ℝ) : ℕ → Matrix ι ι ℂ
  | 0 => ∑ γ, hamTerm a h h' γ
  | k + 1 => ∑ γ, (hamTerm a h h' γ * nestedComm a h h' k - nestedComm a h h' k * hamTerm a h h' γ)

/-- Lemma 11-type row sums (with `r' = 0`) for the coefficients of `W^{(k)}`, in every index position:
for `g = C · g_d(N)`, `Σ_q |h_pq| ≤ g` for every `p` and `Σ_p |h_pq| ≤ g` for every `q`, and for each of
the four positions of `h'_pqrs`, the sum of `|h'_pqrs|` over the other three indices is `≤ g`. -/
def CoeffRowSums {N : ℕ} (d : ℕ) (C : ℝ) (h : Fin N → Fin N → ℝ)
    (h' : Fin N → Fin N → Fin N → Fin N → ℝ) : Prop :=
  (∀ p, ∑ q, |h p q| ≤ C * gd d N) ∧
  (∀ q, ∑ p, |h p q| ≤ C * gd d N) ∧
  (∀ p, ∑ q, ∑ r, ∑ s, |h' p q r s| ≤ C * gd d N) ∧
  (∀ q, ∑ p, ∑ r, ∑ s, |h' p q r s| ≤ C * gd d N) ∧
  (∀ r, ∑ p, ∑ q, ∑ s, |h' p q r s| ≤ C * gd d N) ∧
  (∀ s, ∑ p, ∑ q, ∑ r, |h' p q r s| ≤ C * gd d N)

end AtomicOrbitalSim


