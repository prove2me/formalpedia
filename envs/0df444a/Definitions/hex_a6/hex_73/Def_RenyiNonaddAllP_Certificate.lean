-- Prove2me | Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate
-- name    : RenyiNonaddAllP_Certificate
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:51.265483+00:00
-- url     : https://prove2.me/theorems/a673eb9a-e04e-5f82-93fe-d22f1b0e5c98
-- title:
--   $k_{\mathrm{high}}(p)$ (70), $\bar u_{k,t}$, $L^*_{k,t}$, $h_k$, $q_t$, $\mathcal U_{k,t}$ (Appendix C)
-- statement:
--   Section VI-B (70), p. 12 and Appendix C, pp. 21-22.
--
--   - $k_{\mathrm{high}}(p)=\min\{k\ge2:\exists t\in(k^{-2},1),\ S_p(\lambda^{\mathrm{Bell}}_{k,t})<2\min_{\sigma\in K_{k,t}}S_p(\sigma)\}$, $\min\emptyset=+\infty$.
--   - $\bar u_{k,t}=(\sqrt{t(1-k^{-1})}+\sqrt{(1-t)k^{-1}})^2$; $L^*_{k,t}=\max_{\lambda\in\Lambda_{k,t}}\lambda_1$; $h_k(x)=-x\log x-(1-x)\log\frac{1-x}{k-1}$.
--   - $q_t(a,z)=\frac{a-z+\sqrt{a^2-2az(1-2t)+z^2}}2$; $\mathcal U_{k,t}(L,z)=z/k+q_t(1-L,z)+(k-1)q_t(-L,z)$.
--
--   **Formalization Note** $k_{\mathrm{high}}$ takes values in $\mathbb N_\infty$, where the infimum of the empty set is $\top=+\infty$. $L^*_{k,t}$ is a real `sSup` (the maximum over the compact set $\Lambda_{k,t}$).
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section II-VI and Appendices A-C (see the module header)

import Mathlib
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies

/-!
# Output-dimension threshold and the Appendix C certificate quantities

arXiv:2607.15210v2, Section VI-B (70), p. 12; Appendix C, Lemmas C.1-C.2, pp. 21-22.

* `k_high(p) = min{k ≥ 2 : ∃ t ∈ (k^{-2}, 1), S_p(λ^Bell_{k,t}) < 2 min_{σ ∈ K_{k,t}} S_p(σ)}`,
  `min ∅ = +∞` (70), valued in `ℕ∞`;
* `ū_{k,t} = (√(t(1 − k⁻¹)) + √((1 − t)k⁻¹))²`, `L*_{k,t} = max_{λ ∈ Λ_{k,t}} λ_1`,
  `h_k(x) = −x log x − (1 − x) log((1 − x)/(k − 1))` (Lemma C.1);
* `q_t(a, z) = (a − z + √(a² − 2az(1 − 2t) + z²))/2`,
  `U_{k,t}(L, z) = z/k + q_t(1 − L, z) + (k − 1) q_t(−L, z)` (Lemma C.2).
-/

noncomputable section

namespace RenyiNonaddAllP

/-- `k_high(p) = min{k ≥ 2 : ∃ t ∈ (k^{-2}, 1), S_p(λ^Bell_{k,t}) < 2 min_{σ ∈ K_{k,t}} S_p(σ)}`
with `min ∅ = +∞` ((70), p. 12): the infimum in `ℕ∞` (where `sInf ∅ = ⊤`). -/
def khigh (p : ℝ) : ℕ∞ :=
  sInf ((fun k : ℕ => (k : ℕ∞)) ''
    {k : ℕ | 2 ≤ k ∧ ∃ t : ℝ, 1 / (k : ℝ) ^ 2 < t ∧ t < 1 ∧
      renyiM p (lamBell k t) < 2 * minK p k t})

/-- `ū_{k,t} = (√(t(1 − k⁻¹)) + √((1 − t)k⁻¹))²` (Lemma C.1, p. 21). -/
def ubar (k : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (t * (1 - 1 / (k : ℝ))) + Real.sqrt ((1 - t) / (k : ℝ))) ^ 2

/-- `L*_{k,t} = max_{λ ∈ Λ_{k,t}} λ_1` (Lemma C.1, p. 21), the first coordinate being index `0`
(`0` when `k = 0`). -/
def Lstar (k : ℕ) (t : ℝ) : ℝ :=
  if h : 0 < k then sSup ((fun l : Fin k → ℝ => l ⟨0, h⟩) '' Lam k t) else 0

/-- `h_k(x) = −x log x − (1 − x) log((1 − x)/(k − 1))` (Lemma C.1, p. 21). -/
def hk (k : ℕ) (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log ((1 - x) / ((k : ℝ) - 1))

/-- `q_t(a, z) = (a − z + √(a² − 2az(1 − 2t) + z²))/2` (Lemma C.2, p. 22). -/
def qt (t a z : ℝ) : ℝ :=
  (a - z + Real.sqrt (a ^ 2 - 2 * a * z * (1 - 2 * t) + z ^ 2)) / 2

/-- `U_{k,t}(L, z) = z/k + q_t(1 − L, z) + (k − 1) q_t(−L, z)` (Lemma C.2, p. 22). -/
def Ukt (k : ℕ) (t L z : ℝ) : ℝ :=
  z / (k : ℝ) + qt t (1 - L) z + ((k : ℝ) - 1) * qt t (-L) z

end RenyiNonaddAllP


