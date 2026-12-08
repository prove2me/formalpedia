-- Prove2me | Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
-- name    : HighOrderDD_Switching
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:07.448113+00:00
-- url     : https://prove2.me/theorems/a3569509-3771-523b-9b2d-87b925c33b22
-- title:
--   Pulse timings, segments of a labelled partition, conjugation signs γ_σ(g), switching functions and generalized moments $M_{\alpha,m}$
-- statement:
--   Normalized time is $[0,1]$.
--
--   - **Pulse timings** (Theorem 1, item 1): $0<\tau_1<\cdots<\tau_L<1$.
--   - **Segments**: with $\tau_0=0$, $\tau_{L+1}=1$, the point $t$ lies in segment $\ell\in\{0,\dots,L\}$ when $\ell=\#\{i:\tau_i\le t\}$; for $t\in[0,1]$ these are the subintervals $[0,\tau_1),[\tau_1,\tau_2),\dots,[\tau_L,1]$.
--   - **Conjugation sign**: for matrices $g,\sigma$, $\gamma_\sigma(g)=1$ if $g^\dagger\sigma g=\sigma$ and $-1$ otherwise. For $g$ in the Pauli group and a Pauli string $\sigma$, $g^\dagger\sigma g=\pm\sigma$, so this is the sign of Eq. (S4), $g^\dagger\sigma g=\gamma_\sigma(g)\sigma$.
--   - **Switching function** of a labelled partition with labels $g_0,\dots,g_L$ (control propagator $U_c=g_\ell$ on segment $\ell$): $y_\sigma(t)=\gamma_\sigma(g_\ell)$ for $t$ in segment $\ell$, i.e. $U_c^\dagger\sigma U_c=y_\sigma\sigma$ (Eq. (5)).
--   - **Generalized moment** (Eq. (6)): $M_m(y)=\int_0^1 y(\tau)\tau^m\,d\tau$.
--
--   **Formalization Note** The segment index counts the pulse times $\le t$, which places $\tau_\ell$ in segment $\ell$ (half-open segments, the last one closed at $1$). Adjacent segments may carry the same label. The sign is defined for arbitrary matrices; it is the paper's $\gamma$ whenever $g^\dagger\sigma g=\pm\sigma$ with $\sigma\neq0$.
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, Eqs. (5)-(7) and the labelled partition, p. 3

import Mathlib

set_option autoImplicit false

/-!
Labelled partitions of normalized time, switching functions and generalized moments
(L. Kim and M. Marvian, *High-order dynamical decoupling in the weak-coupling regime*,
arXiv:2602.05343v2, Eqs. (5)-(7) and the labelled partition, p. 3).
-/

noncomputable section

open Matrix

namespace HighOrderDD

/-- Normalized interior pulse timings `0 < τ_1 < ⋯ < τ_L < 1` (arXiv:2602.05343v2, Theorem 1,
item 1, p. 3); `τ i` is `τ_{i+1}`. -/
def IsPulseTimes {L : ℕ} (τ : Fin L → ℝ) : Prop :=
  StrictMono τ ∧ ∀ i, 0 < τ i ∧ τ i < 1

/-- The index `ℓ ∈ {0, …, L}` of the segment `[τ_ℓ, τ_{ℓ+1})` that contains `t` (with `τ_0 = 0`,
`τ_{L+1} = 1`, the last segment `[τ_L, 1]` closed): the number of pulse times `τ_i ≤ t`. For
strictly increasing `τ` and `t ∈ [0, 1]` this is the segment of the labelled partition of p. 3. -/
def segIndex {L : ℕ} (τ : Fin L → ℝ) (t : ℝ) : Fin (L + 1) :=
  ⟨(Finset.univ.filter (fun i => τ i ≤ t)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- The conjugation sign `γ_σ(g) ∈ {±1}` of `g† σ g = γ_σ(g) σ` (arXiv:2602.05343v2, Eq. (5),
p. 3, and Eq. (S4)): `1` if `g† σ g = σ`, else `-1`. For a Pauli-group element `g` and a Pauli
string `σ` one has `g† σ g = ± σ` with `σ ≠ -σ`, so this is the paper's sign. -/
def conjSign {ι : Type*} [Fintype ι] (g σ : Matrix ι ι ℂ) : ℝ :=
  open scoped Classical in if gᴴ * σ * g = σ then 1 else -1

/-- The (normalized) switching function `y_σ(τ)` of the labelled partition with interior pulse
times `τ` and segment labels `lab ℓ` (the control propagator is `U_c = lab ℓ` on the `ℓ`-th
segment): `U_c† σ U_c = y_σ σ`, i.e. `y_σ(t) = γ_σ(lab ℓ)` for `t` in segment `ℓ`
(arXiv:2602.05343v2, Eq. (5) and the labelled partition, p. 3). -/
def switchingFn {ι : Type*} [Fintype ι] {L : ℕ} (τ : Fin L → ℝ)
    (lab : Fin (L + 1) → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  conjSign (lab (segIndex τ t)) σ

/-- The generalized moment `M_m = ∫_0^1 y(τ) τ^m dτ` of a function `y` on normalized time
(arXiv:2602.05343v2, Eq. (6), p. 3). -/
def moment (y : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, y t * t ^ m

end HighOrderDD


