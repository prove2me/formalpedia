-- Prove2me | Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
-- name    : PriorAgnosticIC_psiMax
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:18.847869+00:00
-- url     : https://prove2.me/theorems/11b8f209-6b7c-5dd9-8988-eaac17c93aa4
-- title:
--   Definitions 4.1-4.2 — one-sided, max and mean dispersion, and $W_2$
-- statement:
--   $\Psi_{\mathcal D}(t)=\sum_s\mathcal D(s)|t-s|$; $\Psi_{\max}(\mathcal D)=\max_{t\in I}\Psi_{\mathcal D}(t)$ over $I=\{t:\min\operatorname{supp}\mathcal D\le t\le\max\operatorname{supp}\mathcal D\}$; $\Phi(\mathcal D)=\sum_{s,t}\mathcal D(s)\mathcal D(t)|t-s|$; $W_2(\mathcal D)=\sum_t\mathcal D(t)^2$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Definitions 4.1-4.2, pp. 10-11 (PDF 10-11)

import Mathlib

set_option autoImplicit false

namespace PriorAgnosticIC

/-- **One-sided dispersion** `Ψ_D(t) = E_{s∼D}[|t − s|] = Σ_s D(s) |t − s|`.

arXiv:2602.20465v1, Definition 4.1, p. 10 (PDF 10). -/
noncomputable def psiD {T : ℕ} (D : Fin T → ℝ) (t : Fin T) : ℝ :=
  ∑ s : Fin T, D s * |((t : ℕ) : ℝ) - ((s : ℕ) : ℝ)|

/-- The **smallest contiguous set of rounds enclosing the support of `D`**,
`I = {t : min supp D ≤ t ≤ max supp D}`: the rounds with a support point at or before them and
one at or after them. -/
noncomputable def supportHull {T : ℕ} (D : Fin T → ℝ) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter (fun t => (∃ s, s ≤ t ∧ D s ≠ 0) ∧ ∃ s, t ≤ s ∧ D s ≠ 0)

/-- **Max dispersion** `Ψ_max(D) = max_{t ∈ I} Ψ_D(t)` over the hull `I` of the support of `D`.

arXiv:2602.20465v1, Definition 4.1, p. 10 (PDF 10).

**Formalization Note.** The hull is nonempty for every temporal belief; the value `0` in the
other branch is only reached when `D` vanishes identically, which is not a temporal belief. -/
noncomputable def psiMax {T : ℕ} (D : Fin T → ℝ) : ℝ :=
  if h : (supportHull D).Nonempty then (supportHull D).sup' h (psiD D) else 0

/-- **Mean dispersion** `Φ(D) = E_{s,t∼D}[|t − s|] = Σ_{s,t} D(s) D(t) |t − s|`.

arXiv:2602.20465v1, Definition 4.2, p. 11 (PDF 11). -/
noncomputable def phiD {T : ℕ} (D : Fin T → ℝ) : ℝ :=
  ∑ s : Fin T, ∑ t : Fin T, D s * D t * |((t : ℕ) : ℝ) - ((s : ℕ) : ℝ)|

/-- `W_2(D) = Σ_t D(t)² = ‖D‖₂²`.

arXiv:2602.20465v1, Lemma 4.2, p. 12 (PDF 12). -/
noncomputable def W2 {T : ℕ} (D : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, D t ^ 2

end PriorAgnosticIC


