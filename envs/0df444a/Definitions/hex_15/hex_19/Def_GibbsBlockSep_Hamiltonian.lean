-- Prove2me | Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
-- name    : GibbsBlockSep_Hamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:54.251164+00:00
-- url     : https://prove2.me/theorems/1519172a-bb04-58ab-ab94-d21b29393c55
-- title:
--   Geometrically $r$-local ring Hamiltonian, $H\setminus k$, $H_\Lambda$, $H_{\Lambda\setminus b}$, Gibbs state, $C_\beta$, $\tilde C_\beta$, $m$
-- statement:
--   A geometrically $r$-local ring Hamiltonian (p. 2) is $H=\sum_{j=1}^N h_j$ with $r\ge2$, each $h_j$ Hermitian, supported on the window $[j,j+r-1]$ (modulo $N$, periodic boundary conditions) and $\|h_j\|_\infty\le1$.
--
--   * $H\setminus k$ removes every term whose window contains site $k$ (Theorem A1).
--   * $H_\Lambda$ keeps the terms whose window lies in $\Lambda$ (Corollary A1: "all terms whose support is not contained in $B_j$ removed").
--   * $H_{\Lambda\setminus b}$ keeps the terms of $H_\Lambda$ whose window does not contain $b$ (Lemma A2).
--   * $g_\beta=e^{-\beta H}/\operatorname{tr}e^{-\beta H}$ (Eq. (1)).
--   * $C_\beta=\exp(\exp(c_r\tilde\beta))$, $c_r=e^{16r}$, $\tilde\beta=\max(1,\beta)$ (Theorem 1); $\tilde C_\beta=\exp(\exp(40\tilde\beta r^2))$ (Lemma A2).
--   * $m(\beta,\gamma)$ is $\exp[r\tilde\beta(20/\gamma)^{2r}]$ rounded up to an odd integer, i.e. the least odd natural number at least that real (Theorem A1).
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, p. 2 (Eq. (1), Theorem 1), p. 6 (Theorem A1), p. 7 (Corollary A1, Lemma A2)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- The window `[j, j + r - 1]` (labels modulo `N`) of the local term `h_j`, for the term with
index `j : Fin N`, i.e. label `j.val + 1` (p. 2: `supp(h_j) = [j, j+r-1]`, the sum `j + r - 1`
understood modulo `N`). -/
def termWindow (N r : ℕ) [NeZero N] (j : Fin N) : Finset (Fin N) :=
  cyc N ((j.val : ℤ) + 1) ((j.val : ℤ) + r)

/-- A geometrically `r`-local Hamiltonian on the ring of `N` qubits (p. 2):
`H = ∑_{j=1}^N h_j`, `r ≥ 2`, each local term `h_j` Hermitian, supported on its window
`[j, j + r - 1]` (modulo `N`: periodic boundary conditions), with `‖h_j‖_∞ ≤ 1`.
`term j` is the term with label `j.val + 1`. -/
structure RingHam (N r : ℕ) [NeZero N] where
  /-- The local terms `h_1, …, h_N`. -/
  term : Fin N → Op N
  two_le : 2 ≤ r
  hermitian : ∀ j, (term j).IsHermitian
  supported : ∀ j, IsSupportedOn (term j) (termWindow N r j : Set (Fin N))
  norm_le : ∀ j, opNorm (term j) ≤ 1

namespace RingHam

variable {N r : ℕ} [NeZero N]

/-- `H = ∑_j h_j`. -/
def ham (H : RingHam N r) : Op N := ∑ j, H.term j

/-- `H\k`: `H` with all local terms acting on qubit `k` removed (Theorem A1); a term `h_j` is removed
iff `k` lies in its window `[j, j + r - 1]`. -/
def hamMinusSite (H : RingHam N r) (k : Fin N) : Op N :=
  ∑ j ∈ Finset.univ.filter (fun j => k ∉ termWindow N r j), H.term j

/-- `H_Λ`: the restriction of `H` to the region `Λ`, keeping exactly the terms whose window lies in
`Λ` (Corollary A1: "all terms whose support is not contained in `B_j` removed"). -/
def hamRegion (H : RingHam N r) (Λ : Finset (Fin N)) : Op N :=
  ∑ j ∈ Finset.univ.filter (fun j => termWindow N r j ⊆ Λ), H.term j

/-- `H_{Λ\b}`: `H_Λ` with all interactions whose support includes site `b` removed (Lemma A2). -/
def hamRegionMinus (H : RingHam N r) (Λ : Finset (Fin N)) (b : Fin N) : Op N :=
  ∑ j ∈ Finset.univ.filter (fun j => termWindow N r j ⊆ Λ ∧ b ∉ termWindow N r j), H.term j

/-- The Gibbs state `g_β = exp(-βH) / tr exp(-βH)` (Eq. (1)). -/
def gibbs (H : RingHam N r) (β : ℝ) : Op N :=
  (Matrix.trace (expNeg β H.ham))⁻¹ • expNeg β H.ham

end RingHam

/-- `C_β = exp(exp(c_r β̃))` with `c_r = exp(16 r)` and `β̃ = max(1, β)` (Theorem 1). -/
def Cbeta (r : ℕ) (β : ℝ) : ℝ := Real.exp (Real.exp (Real.exp (16 * (r : ℝ)) * betaTilde β))

/-- `C̃_β = exp(exp(40 β̃ r²))` (Lemma A2). -/
def Ctilde (r : ℕ) (β : ℝ) : ℝ := Real.exp (Real.exp (40 * betaTilde β * (r : ℝ) ^ 2))

/-- `m = exp[r β̃ (20/γ)^{2r}]` rounded up to an odd integer (Theorem A1): the least odd natural
number `≥ exp[r β̃ (20/γ)^{2r}]`. -/
def mParam (r : ℕ) (β γ : ℝ) : ℕ :=
  let x := ⌈Real.exp ((r : ℝ) * betaTilde β * (20 / γ) ^ (2 * r))⌉₊
  if Odd x then x else x + 1

end GibbsBlockSep


