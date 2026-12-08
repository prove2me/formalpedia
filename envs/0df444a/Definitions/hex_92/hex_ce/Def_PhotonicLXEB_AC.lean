-- Prove2me | Definitions.hex_92.hex_ce.Def_PhotonicLXEB_AC
-- name    : PhotonicLXEB_AC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:21.576053+00:00
-- url     : https://prove2.me/theorems/92ce4d3d-7a96-5385-81c6-3e4fabb25226
-- title:
--   Anticoncentration scores $\mathrm{AC}_\rho(\mathbf n)$, $\mathrm{AC}^{(n)}_\rho$ and $\mathrm{AC}(m,n)$
-- statement:
--   - $\mathrm{AC}_\rho(\mathbf n)=|\mathcal S_{m,n}|^2\,\mathbb E_U[p_{\rho,U}(\mathbf n)^2]$ (Eq. (64), second form).
--   - $\mathrm{AC}^{(n)}_\rho=\mathbb E_{\mathbf n}[\mathrm{AC}_\rho(\mathbf n)]=|\mathcal S_{m,n}|\,\mathrm{LXE}^{(n)}_{\mathrm{ref}}(\rho)$ (Eq. (65)).
--   - $\mathrm{AC}(m,n)=\mathrm{AC}^{(n)}_{|\mathbf n_0\rangle\langle\mathbf n_0|}$ for the collision-free input (Theorem 1).
--
--   **Formalization Note** Eq. (64) also writes $\mathrm{AC}_\rho(\mathbf n)$ as $\mathbb E[p^2]/\mathbb E[p]^2$; the definition uses the paper's second form, which uses $\mathbb E_U[p_{\rho,U}(\mathbf n)]=1/|\mathcal S_{m,n}|$.
-- source:
--   arXiv:2604.15258v2, Eqs. (64)-(65), p. 18; Theorem 1, p. 18

import Mathlib
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef

namespace PhotonicLXEB

/-!
# Anticoncentration scores `AC_ρ(n)`, `AC^{(n)}_ρ` and `AC(m, n)`

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Eqs. (64)–(65), p. 18, and
Theorem 1, p. 18.

* `acOut ρ n = AC_ρ(n) = |S_{m,n}|² E_{U∼Haar(m)}[p_{ρ,U}(n)²]` (Eq. (64), second form).
* `acAvg ρ = AC^{(n)}_ρ = E_{n∼U_{m,n}}[AC_ρ(n)] = |S_{m,n}| LXE^{(n)}_ref(ρ)` (Eq. (65)).
* `AC m n = AC^{(n)}_{|n₀⟩⟨n₀|}`, the average anticoncentration score of the collision-free input
  (Theorem 1: "`AC_{|n₀⟩⟨n₀|} := AC(m, n)`").
-/

open MeasureTheory

/-- `AC_ρ(n) = |S_{m,n}|² E_{U∼Haar(m)}[p_{ρ,U}(n)²]` (Eq. (64)). -/
noncomputable def acOut {m n : ℕ} (ρ : Op m n) (v : Fin m → ℕ) : ℝ :=
  ((occPatterns m n).card : ℝ) ^ 2 *
    ∫ U, (outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v) ^ 2 ∂QAdvFew.PoQOracle.Supplement.haarU (Fin m)

/-- `AC^{(n)}_ρ = |S_{m,n}| LXE^{(n)}_ref(ρ)` (Eq. (65)). -/
noncomputable def acAvg {m n : ℕ} (ρ : Op m n) : ℝ :=
  ((occPatterns m n).card : ℝ) * lxeRef ρ

/-- `AC(m, n) = AC^{(n)}_{|n₀⟩⟨n₀|}` for the collision-free input (Theorem 1). -/
noncomputable def AC (m n : ℕ) : ℝ := acAvg (n0proj m n)

end PhotonicLXEB


