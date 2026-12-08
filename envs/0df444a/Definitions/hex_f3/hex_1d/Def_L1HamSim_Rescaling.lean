-- Prove2me | Definitions.hex_f3.hex_1d.Def_L1HamSim_Rescaling
-- name    : L1HamSim_Rescaling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:22.340784+00:00
-- url     : https://prove2.me/theorems/f31d7e1a-df8e-5e0a-9efd-999c9e72704d
-- title:
--   Rescaled clock $f(\tau)=\int_0^\tau\|H\|_\infty$ (107) and rescaled Hamiltonian $\tilde H(\varsigma)=H(f^{-1}(\varsigma))/\|H(f^{-1}(\varsigma))\|_\infty$ (108)
-- statement:
--   - `rescaleClock H τ` $=f(\tau)=\int_0^\tau\|H(\sigma)\|_\infty\,d\sigma$ (Eq. (107)); the rescaled total time is $s=f(t)=\|H\|_{\infty,1}$.
--   - `rescaledHam H g ς` $=\tilde H(\varsigma)=H(g(\varsigma))/\|H(g(\varsigma))\|_\infty$ (Eq. (108)), where $g$ plays the role of the inverse clock $f^{-1}:[0,s]\to[0,t]$.
--
--   **Formalization Note.** The inverse $f^{-1}$ is passed explicitly as $g$ instead of being chosen inside the definition (no junk inverse). The theorem that uses it proves that $f$ is a strictly increasing bijection $[0,t]\to[0,s]$ and then quantifies over every $g$ with $g(\varsigma)\in[0,t]$ and $f(g(\varsigma))=\varsigma$ on $[0,s]$; such a $g$ is exactly $f^{-1}$ on $[0,s]$.
-- source:
--   D. W. Berry, A. M. Childs, Y. Su, X. Wang, N. Wiebe, Time-dependent Hamiltonian simulation with L1-norm scaling, arXiv:1906.07115v2, Section 4.1, Eqs. (107)-(108), p. 25

import Mathlib
import Definitions.hex_56.hex_8c.Def_L1HamSim_Operators

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

/-!
# The rescaled clock and the rescaled Hamiltonian

Berry, Childs, Su, Wang, Wiebe, arXiv:1906.07115v2, Section 4.1, p. 25, Eqs. (107)-(108).

* `rescaleClock H τ = f(τ) = ∫_0^τ dσ ‖H(σ)‖_∞` (Eq. (107)); the rescaled total time is
  `s = f(t) = ‖H‖_{∞,1}`.
* `rescaledHam H g ς = H̃(ς) = H(g(ς)) / ‖H(g(ς))‖_∞` (Eq. (108)), where `g` is the inverse
  `f⁻¹ : [0, s] → [0, t]` of the clock. The inverse is passed explicitly: the theorem that uses it
  proves that `f` is a strictly increasing bijection `[0, t] → [0, s]` and quantifies over every
  `g` with `g(ς) ∈ [0, t]` and `f(g(ς)) = ς` on `[0, s]`, which is then exactly `f⁻¹` on `[0, s]`.
-/

namespace L1HamSim

/-- The rescaled clock `f(τ) = ∫_0^τ dσ ‖H(σ)‖_∞` (arXiv:1906.07115v2, Eq. (107), p. 25). -/
def rescaleClock {n : ℕ} (H : ℝ → Mat n) (τ : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..τ, specNorm (H σ)

/-- The rescaled Hamiltonian `H̃(ς) = H(f⁻¹(ς)) / ‖H(f⁻¹(ς))‖_∞` (Eq. (108), p. 25), with the
inverse clock `f⁻¹` supplied as `g`. -/
def rescaledHam {n : ℕ} (H : ℝ → Mat n) (g : ℝ → ℝ) (ς : ℝ) : Mat n :=
  ((specNorm (H (g ς)))⁻¹ : ℝ) • H (g ς)

end L1HamSim


