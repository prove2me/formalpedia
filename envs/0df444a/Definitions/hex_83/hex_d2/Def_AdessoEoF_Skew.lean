-- Prove2me | Definitions.hex_83.hex_d2.Def_AdessoEoF_Skew
-- name    : AdessoEoF_Skew
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:37.195011+00:00
-- url     : https://prove2.me/theorems/83d2136d-533a-5d87-8a95-c1e2dbbfe78e
-- title:
--   Single-mode $\sqrt\rho$, $\delta(\rho)=\|[a,\sqrt\rho]\|_2^2$ and displaced thermal states
-- statement:
--   For a single-mode state $\rho$: $\sqrt\rho=\sum_l\sqrt{\lambda_l}|u_l\rangle\langle u_l|$ from a spectral decomposition, and
--
--   $$
--   \delta(\rho)=\|[a,\sqrt\rho]\|_2^2
--   $$
--
--   (Eq. (S123), equal to $I_{WY}(\rho,x)+I_{WY}(\rho,p)$). The thermal state is $\tau_s=(1-s^2)\sum_n s^{2n}|n\rangle\langle n|$, $0\le s<1$ (Eq. (S43)), and $D(\alpha)\tau_sD(\alpha)^\dagger$ is a displaced thermal state.
--
--   **Formalization Note** $\delta$ is a sum of nonnegative terms in $[0,\infty]$.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Sec. S9, Eqs. (S123)-(S124), p. 18; Eq. (S43), p. 9

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal ComplexConjugate

namespace AdessoEoF

/-!
# Single-mode states: `√ρ`, the skew quantity `δ(ρ)` and displaced thermal states

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
Sec. S9, p. 18, Eqs. (S123)–(S124); Eq. (S43).

A single mode has Fock index `Occ Unit` (`≃ ℕ`).
* `sqrtMat ρ = √ρ = ∑ₗ √λₗ |uₗ⟩⟨uₗ|` from a spectral decomposition.
* `skewDelta ρ = δ(ρ) = ‖[a, √ρ]‖₂²` (Eq. (S123)), with `(aK)_{mn} = √(m+1) K_{m+1,n}` and
  `(Ka)_{mn} = √n K_{m,n−1}`, in `ℝ≥0∞`.
* `thermal s = (1 − s²) ∑ₙ s^{2n} |n⟩⟨n|`, `0 ≤ s < 1` (Eq. (S43)), and
  `dispThermal α s = D(α) τ_s D(α)†`.

**Formalization Note.** `√ρ` is computed from a spectral decomposition chosen with
`Classical.choose`; the functional calculus makes the result independent of the choice.
-/

open Classical in
/-- `√ρ` from a spectral decomposition of `ρ`. -/
noncomputable def sqrtMat {ι : Type*} (ρ : ι → ι → ℂ) : ι → ι → ℂ :=
  if h : ∃ lam : ℕ → ℝ, ∃ u : ℕ → ι → ℂ, IsSpectral ρ lam u then
    fun i j => ∑' l, (Real.sqrt (h.choose l) : ℂ) * h.choose_spec.choose l i *
      conj (h.choose_spec.choose l j)
  else 0

/-- `δ(ρ) = ‖[a, √ρ]‖₂²` for a single-mode state (Eq. (S123)). -/
noncomputable def skewDelta (ρ : Occ Unit → Occ Unit → ℂ) : ℝ≥0∞ :=
  ∑' m : Occ Unit, ∑' n : Occ Unit,
    ENNReal.ofReal (‖lowerM () (fun l => sqrtMat ρ l n) m -
      raiseM () (fun l => sqrtMat ρ m l) n‖ ^ 2)

/-- The thermal state `τ_s = (1 − s²) ∑ₙ s^{2n} |n⟩⟨n|` (Eq. (S43)). -/
noncomputable def thermal (s : ℝ) : Occ Unit → Occ Unit → ℂ :=
  fun m n => if m = n then (((1 - s ^ 2) * s ^ (2 * m ())  : ℝ) : ℂ) else 0

/-- The displaced thermal state `D(α) τ_s D(α)†`. -/
noncomputable def dispThermal (α : ℂ) (s : ℝ) : Occ Unit → Occ Unit → ℂ :=
  fun m n => ∑' l : Occ Unit,
    dispEntry α (m ()) (l ()) * (((1 - s ^ 2) * s ^ (2 * l ())  : ℝ) : ℂ) *
      conj (dispEntry α (n ()) (l ()))

end AdessoEoF


