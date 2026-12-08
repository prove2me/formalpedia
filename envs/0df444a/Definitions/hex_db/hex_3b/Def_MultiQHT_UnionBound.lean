-- Prove2me | Definitions.hex_db.hex_3b.Def_MultiQHT_UnionBound
-- name    : MultiQHT_UnionBound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:15.18996+00:00
-- url     : https://prove2.me/theorems/db3b4c40-69b4-57ee-b694-900ad69e8283
-- title:
--   Sequential projective measurement (160)–(162) and measured Rényi quantities (167)–(169)
-- statement:
--   Let $\Pi_1,\dots,\Pi_m$ be operators on $E$ (in the theorems, orthogonal projections) and $\rho$ an operator on $E$.
--
--   1. **(160).** $K_0=\Pi_m\cdots\Pi_1$.
--   2. **(161).** $\mathrm{Succ}=\operatorname{Tr}[K_0\rho K_0^\dagger]$, $\mathrm{Fail}=1-\mathrm{Succ}$ and $\mathrm{Loss}=\sum_t\operatorname{Tr}[\rho\bar\Pi_t]$ with $\bar\Pi_t=\mathbf1-\Pi_t$.
--   3. **(162).** $\rho_m=K_0\rho K_0^\dagger/\mathrm{Succ}$ (in Lean, $0$ when $\mathrm{Succ}=0$).
--   4. **(168).** $Q^{\mathbb M}_\alpha(A\|B)=\inf_{\{M_z\}}\sum_z(\operatorname{Tr}[M_zA])^\alpha(\operatorname{Tr}[M_zB])^{1-\alpha}$ over POVMs.
--   5. **(167).** $D^{\mathbb M}_\alpha=(\alpha-1)^{-1}\log Q^{\mathbb M}_\alpha$, with $+\infty$ when $Q^{\mathbb M}_\alpha=0$.
--   6. **(169).** $L_\alpha(\ell)=1$ for $0<\alpha\le\frac12$ and $(1+\ell)^{1-2\alpha}$ for $\frac12\le\alpha<1$.
--
--   **Formalization Note** The infimum in (168) is taken over POVMs with finitely many outcomes, which gives the same value as countable POVMs. Truncating a countable POVM to $\{M_1,\dots,M_N,\sum_{z>N}M_z\}$ changes the sum by tail terms that tend to $0$.
-- source:
--   arXiv:2606.06246v1, Appendix A, (160)-(162) and (167)-(169), p. 20

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02

/-!
Appendix A of H.-C. Cheng and P.-C. Liu, *Multiple Quantum Hypothesis Testing: One-Shot Pairwise
Bounds and Sharp Asymptotics*, arXiv:2606.06246v1 (p. 20): sequential projective measurements
(160)–(162) and the measured Rényi quantities (167)–(169).
-/

noncomputable section

namespace MultiQHT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- (160): the Kraus operator `K_0 = Π_m Π_{m−1} ⋯ Π_1` of the sequential measurement
(`proj : Fin m → _` lists `Π_1, …, Π_m`, `proj 0 = Π_1` applied first; the product of the reversed list). -/
def krausZero {m : ℕ} (proj : Fin m → E →L[ℂ] E) : E →L[ℂ] E :=
  (List.ofFn proj).reverse.prod

/-- (161): `Succ = Tr[K_0 ρ K_0†]`. -/
def succProb {m : ℕ} (ρ : E →L[ℂ] E) (proj : Fin m → E →L[ℂ] E) : ℝ :=
  (basisOperatorTrace (krausZero proj * ρ * star (krausZero proj))).re

/-- (161): `Fail = 1 − Succ`. -/
def failProb {m : ℕ} (ρ : E →L[ℂ] E) (proj : Fin m → E →L[ℂ] E) : ℝ :=
  1 - succProb ρ proj

/-- (161): `Loss = Σ_t Tr[ρ Π̄_t]`, `Π̄_t = 1 − Π_t`. -/
def lossSum {m : ℕ} (ρ : E →L[ℂ] E) (proj : Fin m → E →L[ℂ] E) : ℝ :=
  ∑ t, (basisOperatorTrace (ρ * (1 - proj t))).re

/-- (162): the post-measurement state `ρ_m = K_0 ρ K_0† / Succ` (defined by the paper when
`Succ > 0`; in Lean `Succ⁻¹ = 0` when `Succ = 0`, and then `ρ_m = 0`). -/
def postState {m : ℕ} (ρ : E →L[ℂ] E) (proj : Fin m → E →L[ℂ] E) : E →L[ℂ] E :=
  ((succProb ρ proj)⁻¹ : ℂ) • (krausZero proj * ρ * star (krausZero proj))

/-- (168): the measured Rényi quantity
`Q^M_α(A‖B) = inf_{{M_z}} Σ_z (Tr[M_z A])^α (Tr[M_z B])^{1−α}`, the infimum over POVMs with
finitely many outcomes (`M_z ≥ 0`, `Σ_z M_z = 1`). -/
def measuredQ (α : ℝ) (A B : E →L[ℂ] E) : ℝ :=
  sInf {q : ℝ | ∃ (N : ℕ) (Mz : Fin N → E →L[ℂ] E), (∀ z, 0 ≤ Mz z) ∧ ∑ z, Mz z = 1 ∧
    q = ∑ z, (basisOperatorTrace (Mz z * A)).re ^ α * (basisOperatorTrace (Mz z * B)).re ^ (1 - α)}

/-- (167): the measured Rényi divergence `D^M_α(A‖B) = (α − 1)⁻¹ log Q^M_α(A‖B)` (in `EReal`; `+∞`
when `Q^M_α(A‖B) = 0`). -/
def measuredD (α : ℝ) (A B : E →L[ℂ] E) : EReal :=
  if measuredQ α A B ≤ 0 then ⊤ else ((Real.log (measuredQ α A B) / (α - 1) : ℝ) : EReal)

/-- (169): `L_α(ℓ) = 1` for `0 < α ≤ 1/2` and `(1 + ℓ)^{1−2α}` for `1/2 ≤ α < 1`. -/
def LFun (α ℓ : ℝ) : ℝ :=
  if α ≤ 1 / 2 then 1 else (1 + ℓ) ^ (1 - 2 * α)

end MultiQHT


