-- Prove2me | Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
-- name    : RenyiNonaddAllP_Bodies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:56.753505+00:00
-- url     : https://prove2.me/theorems/60ea0c11-c134-5981-aa0a-430611bdf8bd
-- title:
--   $\mathcal D_{k,t}$, $\Lambda_{k,t}$, $K_{k,t}$, $d_H^{(1)}$, $B$, $r_{k,t}$, $Z_{k,t}$, $\alpha_{k,t}$, $\beta_{k,t}$, $\lambda^{\mathrm{Bell}}_{k,t}$, $A_p(t)$, $B_{p,r}(\gamma)$
-- statement:
--   Objects of Lemma II.3 (18), Section III (21)-(24), (27), Section IV (35)-(42), (45) and Theorem V.1 (53)-(54).
--
--   - $c_t(u)=(\sqrt{t(1-u)}-\sqrt{(1-t)u})^2$; $\mathcal D_{k,t}=\{u\in[0,1]^k:\sum_ic_t(u_i)\le1/k\}$.
--   - $\Lambda_{k,t}=\{u/\sum_iu_i:u\in\mathcal D_{k,t},\ \sum_iu_i>0\}$; $K_{k,t}=\{U\operatorname{diag}(\lambda)U^*:\lambda\in\Lambda_{k,t},U\in U(k)\}$.
--   - The trace-norm Hausdorff distance $d_H^{(1)}(C,K)=\max(\sup_{\rho\in C}\inf_{\sigma\in K}\|\rho-\sigma\|_1,\sup_{\sigma\in K}\inf_{\rho\in C}\|\rho-\sigma\|_1)$; $B=\{H\in M^{sa}_k:\|H\|_\infty\le1\}$; $\min_{\sigma\in K_{k,t}}S_p(\sigma)$.
--   - $r_{k,t}=k^2(1-t)/(k^4t-2k^2t+1)$; $Z_{k,t}=r_{k,t}\psi^+_k+(1-r_{k,t})I_{k^2}/k^2$; $\beta_{k,t}=(1-r_{k,t})/k^2$, $\alpha_{k,t}=\beta_{k,t}+r_{k,t}$; $\lambda^{\mathrm{Bell}}_{k,t}=(\alpha_{k,t},\beta_{k,t},\dots,\beta_{k,t})$ with $k^2-1$ copies of $\beta_{k,t}$.
--   - $A_p(t)=\frac{t^{-p}-1-p(t^{-1}-1)}{p-1}$ ($p\ne1$), $A_1(t)=t^{-1}\log t^{-1}-t^{-1}+1$; $B_{p,r}(\gamma)=\frac{p\gamma-r^2[(1+\gamma/r^2)^p-1]}{1-p}$ ($p\ne1$), $B_{1,r}(\gamma)=(r^2+\gamma)\log(1+\gamma/r^2)-\gamma$.
--
--   **Formalization Note** The side condition $\sum_iu_i>0$ in $\Lambda_{k,t}$ makes the quotient defined; for $t>1/k^2$ (the paper's range) it removes nothing. Suprema and infima are real `sSup`/`sInf`, used on nonempty compact sets. These are not the Belinschi–Collins–Nechita $K_{k,t}$ and $\rho_{k,t}$ of `SuperaddPerm`.
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section II-VI and Appendices A-C (see the module header)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic

/-!
# The limiting output body `K_{k,t}` and the limiting Bell output `Z_{k,t}`

arXiv:2607.15210v2, Lemma II.3 (18), p. 6; Section III (21)-(24), (27), p. 7; Section IV
(36), (39)-(42), (45), pp. 8-9; Theorem V.1 (53)-(54), p. 10.

* `c_t(u) = (√(t(1−u)) − √((1−t)u))²` and `D_{k,t} = {u ∈ [0,1]^k : Σ c_t(u_i) ≤ 1/k}` (18);
* `Λ_{k,t} = {u / Σ u_i : u ∈ D_{k,t}}` (21) and `K_{k,t} = {U diag(λ) U* : λ ∈ Λ_{k,t}, U ∈ U(k)}`
  (22);
* the trace-norm Hausdorff distance `d_H^{(1)}` (24), the operator-norm unit ball `B` of Hermitian
  matrices (27), `min_{σ ∈ K_{k,t}} S_p(σ)`;
* `r_{k,t}` (36), `Z_{k,t} = r_{k,t} ψ⁺_k + (1 − r_{k,t}) I_{k²}/k²` (35), `α_{k,t}`, `β_{k,t}` (40)-(41),
  `λ^Bell_{k,t}` (42), `A_p(t)` (45) and `B_{p,r}(γ)` (53)-(54).
-/

noncomputable section

namespace RenyiNonaddAllP

open Matrix

/-- `c_t(u) = (√(t(1−u)) − √((1−t)u))²` ((18), p. 6; (23), p. 7). -/
def ct (t u : ℝ) : ℝ :=
  (Real.sqrt (t * (1 - u)) - Real.sqrt ((1 - t) * u)) ^ 2

/-- `D_{k,t} = {u ∈ [0,1]^k : Σ_i c_t(u_i) ≤ 1/k}` ((18), p. 6). -/
def Dkt (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {u | (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i, ct t (u i) ≤ 1 / (k : ℝ)}

/-- `Λ_{k,t} = {u / Σ_i u_i : u ∈ D_{k,t}}` ((21), p. 7), with the side condition `Σ_i u_i > 0`
under which the quotient is defined. For `t > 1/k²` (the paper's range) every `u ∈ D_{k,t}` has
`Σ_i u_i > 0`, so the side condition removes nothing. -/
def Lam (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {l | ∃ u ∈ Dkt k t, 0 < ∑ i, u i ∧ l = fun i => u i / ∑ j, u j}

/-- `K_{k,t} = {U diag(λ) U* : λ ∈ Λ_{k,t}, U ∈ U(k)}` ((22), p. 7). -/
def Kkt (k : ℕ) (t : ℝ) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {σ | ∃ l ∈ Lam k t, ∃ U ∈ Matrix.unitaryGroup (Fin k) ℂ,
    σ = U * Matrix.diagonal (fun i => (l i : ℂ)) * star U}

/-- The Hausdorff distance induced by the trace norm ((24), p. 7):
`d_H^{(1)}(C, K) = max(sup_{ρ ∈ C} inf_{σ ∈ K} ‖ρ − σ‖₁, sup_{σ ∈ K} inf_{ρ ∈ C} ‖ρ − σ‖₁)`
(real `sSup`/`sInf`; every use is on nonempty compact sets). -/
def hausdorff1 {m : Type*} [Fintype m] [DecidableEq m] (C K : Set (Matrix m m ℂ)) : ℝ :=
  max (sSup ((fun ρ => sInf ((fun σ => SuperaddPerm.traceNorm (ρ - σ)) '' K)) '' C))
    (sSup ((fun σ => sInf ((fun ρ => SuperaddPerm.traceNorm (ρ - σ)) '' C)) '' K))

/-- The operator-norm unit ball of Hermitian matrices `B = {H ∈ M^sa_k : ‖H‖_∞ ≤ 1}` ((27), p. 7). -/
def opBall (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {H | H.IsHermitian ∧ SuperaddPerm.opNorm H ≤ 1}

/-- `min_{σ ∈ K_{k,t}} S_p(σ)` ((25), p. 7): the infimum of `S_p` over `K_{k,t}` (a minimum, the set
being compact and nonempty for `0 < t < 1`, `k ≥ 1`). -/
def minK (p : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  sInf (renyi p '' Kkt k t)

/-- `r_{k,t} = k²(1−t)/(k⁴t − 2k²t + 1)` ((36), p. 9). -/
def rkt (k : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) ^ 2 * (1 - t) / ((k : ℝ) ^ 4 * t - 2 * (k : ℝ) ^ 2 * t + 1)

/-- The isotropic state `Z_{k,t} = r_{k,t} ψ⁺_k + (1 − r_{k,t}) I_{k²}/k²` ((35), p. 8). -/
def Zkt (k : ℕ) (t : ℝ) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  ((rkt k t : ℝ) : ℂ) • SuperaddPerm.maxEnt (Fin k) +
    (((1 - rkt k t) / (k : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)

/-- `β_{k,t} = (1 − r_{k,t})/k²` ((39), p. 9; equal to (41)). -/
def betaB (k : ℕ) (t : ℝ) : ℝ :=
  (1 - rkt k t) / (k : ℝ) ^ 2

/-- `α_{k,t} = β_{k,t} + r_{k,t}` ((40), p. 9). -/
def alphaB (k : ℕ) (t : ℝ) : ℝ :=
  betaB k t + rkt k t

/-- `λ^Bell_{k,t} = (α_{k,t}, β_{k,t}, …, β_{k,t})` with `k² − 1` copies of `β_{k,t}` ((42), p. 9),
as a multiset. -/
def lamBell (k : ℕ) (t : ℝ) : Multiset ℝ :=
  alphaB k t ::ₘ Multiset.replicate (k ^ 2 - 1) (betaB k t)

/-- `A_p(t) = (t^{−p} − 1 − p(t^{−1} − 1))/(p − 1)` for `p ≠ 1`, and
`A_1(t) = t^{−1} log t^{−1} − t^{−1} + 1` ((45), p. 9). -/
def Ap (p t : ℝ) : ℝ :=
  if p = 1 then t⁻¹ * Real.log t⁻¹ - t⁻¹ + 1
  else (t ^ (-p) - 1 - p * (t⁻¹ - 1)) / (p - 1)

/-- `B_{p,r}(γ) = (pγ − r²[(1 + γ/r²)^p − 1])/(1 − p)` for `p ≠ 1` (53), and its continuous
extension `B_{1,r}(γ) = (r² + γ) log(1 + γ/r²) − γ` (54) (p. 10). -/
def Bpr (p : ℝ) (r : ℕ) (γ : ℝ) : ℝ :=
  if p = 1 then ((r : ℝ) ^ 2 + γ) * Real.log (1 + γ / (r : ℝ) ^ 2) - γ
  else (p * γ - (r : ℝ) ^ 2 * ((1 + γ / (r : ℝ) ^ 2) ^ p - 1)) / (1 - p)

end RenyiNonaddAllP


