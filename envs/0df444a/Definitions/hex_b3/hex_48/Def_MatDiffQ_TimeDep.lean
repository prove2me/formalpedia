-- Prove2me | Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep
-- name    : MatDiffQ_TimeDep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:52:21.28351+00:00
-- url     : https://prove2.me/theorems/b3485181-789c-5f22-a889-fbc3a0007ae4
-- title:
--   Time-dependent objects: transition matrices W_A, the solution (B12), reverse-order history states, I_{C,D}, ‖W‖_{L1}, V_A(s), N_ξA
-- statement:
--   The objects of Appendix B of arXiv:2605.16195v1, for matrix-valued functions on $[0,t]$ (continuity, $C^1$ and derivatives entrywise).
--
--   * `TDCoeff A t a Γ`: $A$ is $C^1$ on $[0,t]$, $\|A(s)\|\le a$ and $\|A'(s)\|\le\Gamma$ there.
--   * `IsTransition A T W`: $W(s,s)=1$ and $\partial_tW(t,s)=W(t,s)A(t)$ for $s,t\in[0,T]$ ((B6); the anti-time-ordered exponential).
--   * (B12) $X(t)=W_A(t,0)^\dagger DW_B(t,0)+\int_0^tds\,W_A(t,s)^\dagger C(s)W_B(t,s)$.
--   * (B81) $I_C(t_m)=\int_0^hd\tau\,W_A(t_{m+1},t_m+\tau)^\dagger C(t_m+\tau)W_B(t_{m+1},t_m+\tau)$, $t_m=mh$.
--   * (B15) the reverse-order history vector $\sum_{m<R}|m\rangle W(t,0)x+\sum_{m=R}^{R+M-1}|m\rangle W(t,t_{m+1-R})x$ ($t_k=kt/M$) and (B19) $N_A=R\|W(t,0)x\|^2+\sum_{m=R}^{R+M-1}\|W(t,t_{m+1-R})x\|^2$.
--   * (B26) $I_{C,D}=\sum_{m<R}|m\rangle\langle m|\otimes D/R+\sum_{m=R}^{R+M-1}|m\rangle\langle m|\otimes I_C(t_{m-R})$, $h=t/M$.
--   * `L1NormLE W t L`: $\|W\|_{L1}\le L$ for (B31).
--   * (B60) $V_A(s)=\sum_{m<R}|m\rangle\langle m|\otimes W_{A\xi}(t,0)+\sum_{m=R}^{M+R-1}|m\rangle\langle m|\otimes W_{A\xi}(t,t_{m+1-R})$, given the transition matrix of $A_\xi=A-\xi_A1$; (B72) $N_{\xi A}=Re^{2\int_0^t\xi}+\sum_{m=R}^{M+R-1}e^{2\int_{t_{m+1-R}}^t\xi}$.
--
--   **Formalization Note** The transition matrix is a predicate on a two-parameter family; for continuous $A$ the ODE (B6) has exactly one solution on $[0,T]^2$, so statements quantifying over it speak about $W_A$.
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Appendix B, (B6)-(B31), pp. 29-32; (B60), p. 36; (B72), p. 38; (B81), p. 39

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

/-!
Simon, Berry, Somma, arXiv:2605.16195v1 — the time-dependent objects of Appendix B (pp. 29-45).

* continuity, `C¹` regularity and the derivative `A′(s)` of a matrix-valued function on `[0,t]`
  (entrywise);
* the transition matrix `W_A(t,s)`: `dW_A(t,s)/dt = W_A(t,s) A(t)`, `W_A(s,s) = 1` ((B6),
  p. 29; anti-time-ordered, multiplication on the right). It is given as a predicate on a
  two-parameter family; for continuous `A` it has exactly one solution on `[0,T]²`;
* the solution (B12), the short-time integrals `I_C(t_m)` (B81), the reverse-order history
  vectors (B15)/(B16) with `N_A` (B19), `I_{C,D}` (B26), `‖W_A‖_{L1}` (B31), the controlled
  evolution `V_A(s)` (B60) and `N_{ξA}` (B72).
-/

namespace MatDiffQ

open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `A : ℝ → ℂ^{N×N}` is continuous on `S` (entrywise). -/
def MatContOn (A : ℝ → Matrix ι ι ℂ) (S : Set ℝ) : Prop :=
  ∀ i j, ContinuousOn (fun s => A s i j) S

/-- `A` is continuously differentiable on `S` (entrywise). -/
def MatC1On (A : ℝ → Matrix ι ι ℂ) (S : Set ℝ) : Prop :=
  ∀ i j, ContDiffOn ℝ 1 (fun s => A s i j) S

/-- The derivative `A′(s)` within `S` (entrywise). -/
noncomputable def matDeriv (A : ℝ → Matrix ι ι ℂ) (S : Set ℝ) (s : ℝ) : Matrix ι ι ℂ :=
  fun i j => derivWithin (fun u => A u i j) S s

/-- The standing assumptions of Appendix B on a time-dependent coefficient `A` on `[0,t]`
(p. 29; R10): `A` is `C¹` on `[0,t]`, `max_{s∈[0,t]} ‖A(s)‖ ≤ a` and
`max_{s∈[0,t]} ‖A′(s)‖ ≤ Γ` (a known bound on the derivative). -/
def TDCoeff (A : ℝ → Matrix ι ι ℂ) (t a Γ : ℝ) : Prop :=
  MatC1On A (Set.Icc 0 t) ∧ (∀ s ∈ Set.Icc 0 t, specNorm (A s) ≤ a) ∧
    ∀ s ∈ Set.Icc 0 t, specNorm (matDeriv A (Set.Icc 0 t) s) ≤ Γ

/-- `W` is the **transition matrix** of `A` on `[0,T]` ((B6), p. 29):
for all `s, t ∈ [0,T]`, `W(s,s) = 1` and `∂_t W(t,s) = W(t,s) A(t)`. -/
def IsTransition (A : ℝ → Matrix ι ι ℂ) (T : ℝ) (W : ℝ → ℝ → Matrix ι ι ℂ) : Prop :=
  ∀ s ∈ Set.Icc 0 T, W s s = 1 ∧
    ∀ u ∈ Set.Icc 0 T, ∀ i j,
      HasDerivWithinAt (fun v => W v s i j) ((W u s * A u) i j) (Set.Icc 0 T) u

/-- **(B12)** (p. 29): `X(t) = W_A(t,0)† D W_B(t,0) + ∫₀ᵗ ds W_A(t,s)† C(s) W_B(t,s)`. -/
noncomputable def solXT (C : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (WA WB : ℝ → ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (WA t 0)ᴴ * D * WB t 0 + matInt (fun s => (WA t s)ᴴ * C s * WB t s) 0 t

/-- **(B81)** (p. 39): `I_C(t_m) = ∫₀ʰ dτ W_A(t_{m+1}, t_m+τ)† C(t_m+τ) W_B(t_{m+1}, t_m+τ)`,
`t_m = m h`. -/
noncomputable def ICT (C : ℝ → Matrix ι ι ℂ) (WA WB : ℝ → ℝ → Matrix ι ι ℂ) (h : ℝ) (m : ℕ) :
    Matrix ι ι ℂ :=
  matInt (fun τ => (WA ((m + 1) * h) (m * h + τ))ᴴ * C (m * h + τ) *
    WB ((m + 1) * h) (m * h + τ)) 0 h

/-- The unnormalized **reverse-order history vector** of (B15) (p. 30), `t_k = k t / M`:
`∑_{m<R} |m⟩ W(t,0) x + ∑_{m=R}^{R+M−1} |m⟩ W(t, t_{m+1−R}) x`. -/
noncomputable def histRev (W : ℝ → ℝ → Matrix ι ι ℂ) (t : ℝ) (M R : ℕ) (x : ι → ℂ) :
    Fin (M + R) × ι → ℂ :=
  fun p => if (p.1 : ℕ) < R then (W t 0 *ᵥ x) p.2
    else (W t (((p.1 : ℕ) + 1 - R : ℕ) * t / M) *ᵥ x) p.2

/-- **(B19)** (p. 30): `N_A = R ‖W_A(t,0) ϕ‖² + ∑_{m=R}^{R+M−1} ‖W_A(t, t_{m+1−R}) ϕ‖²`. -/
noncomputable def normHistT (W : ℝ → ℝ → Matrix ι ι ℂ) (t : ℝ) (M R : ℕ) (x : ι → ℂ) : ℝ :=
  R * vnorm (W t 0 *ᵥ x) ^ 2 +
    ∑ m ∈ Finset.range M, vnorm (W t (((m + 1 : ℕ) : ℝ) * t / M) *ᵥ x) ^ 2

/-- **(B26)** (p. 31): `I_{C,D} = ∑_{m<R} |m⟩⟨m| ⊗ D/R + ∑_{m=R}^{R+M−1} |m⟩⟨m| ⊗ I_C(t_{m−R})`,
with `h = t/M`. -/
noncomputable def IbigT (C : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) (WA WB : ℝ → ℝ → Matrix ι ι ℂ)
    (t : ℝ) (M R : ℕ) : Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ :=
  fun p q => if p.1 = q.1 then
    (if (p.1 : ℕ) < R then D p.2 q.2 / R else ICT C WA WB (t / M) ((p.1 : ℕ) - R) p.2 q.2)
    else 0

/-- `‖W‖_{L1} ≤ L`, with `‖W‖_{L1} = max{max_{t₁∈[0,t]} ∫₀^{t₁} ‖W(t₁,s)‖ ds,
max_{t₀∈[0,t]} ∫_{t₀}^t ‖W(s,t₀)‖ ds}` ((B31), p. 32). -/
def L1NormLE (W : ℝ → ℝ → Matrix ι ι ℂ) (t L : ℝ) : Prop :=
  (∀ t₁ ∈ Set.Icc 0 t, ∫ s in (0 : ℝ)..t₁, specNorm (W t₁ s) ≤ L) ∧
  (∀ t₀ ∈ Set.Icc 0 t, ∫ s in t₀..t, specNorm (W s t₀) ≤ L)

/-- The controlled time-dependent evolution **(B60)** (p. 36), given the transition matrix
`Wξ` of `A_ξ(s) = A(s) − ξ_A(s) 1`:
`∑_{m<R} |m⟩⟨m| ⊗ W_{Aξ}(t,0) + ∑_{m=R}^{M+R−1} |m⟩⟨m| ⊗ W_{Aξ}(t, t_{m+1−R})`. -/
noncomputable def VAT (Wξ : ℝ → ℝ → Matrix ι ι ℂ) (t : ℝ) (M R : ℕ) :
    Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ :=
  fun p q => if p.1 = q.1 then
    (if (p.1 : ℕ) < R then Wξ t 0 p.2 q.2
      else Wξ t (((p.1 : ℕ) + 1 - R : ℕ) * t / M) p.2 q.2) else 0

/-- **(B72)** (p. 38): `N_{ξA} = ∑_{m<R} e^{2∫₀ᵗ ξ_A} + ∑_{m=R}^{M+R−1} e^{2∫_{t_{m+1−R}}^t ξ_A}`. -/
noncomputable def normXiT (ξ : ℝ → ℝ) (t : ℝ) (M R : ℕ) : ℝ :=
  R * Real.exp (2 * ∫ τ in (0 : ℝ)..t, ξ τ) +
    ∑ m ∈ Finset.range M, Real.exp (2 * ∫ τ in (((m + 1 : ℕ) : ℝ) * t / M)..t, ξ τ)

end MatDiffQ


