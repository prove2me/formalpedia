-- Prove2me | Definitions.hex_14.hex_a6.Def_KeylQIT_GraphCodes_Detects
-- name    : KeylQIT_GraphCodes_Detects
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:42.932325+00:00
-- url     : https://prove2.me/theorems/14a69e4e-7b46-55fa-be55-137176e6cba7
-- title:
--   A code V detects the error configuration Z, (4.30)
-- statement:
--   A code $V:\mathcal H_1^{\otimes N}\to\mathcal H_1^{\otimes M}$ ($\mathcal H_1=\mathbb C^d$) **detects** the error configuration $Z$ if
--   $$\langle V\psi,FV\phi\rangle=\omega(F)\langle\psi,\phi\rangle\qquad\forall F\in\mathfrak E(Z)\qquad(4.30)$$
--   where the number $\omega(F)$ does not depend on $\psi,\phi$.
--
--   **Formalization Note.** $\langle x,y\rangle=\sum_i\overline{x_i}y_i$ (conjugate-linear in the first slot). $Z$ is a `Finset (Fin M)` of factor positions as in `errorSpace`. The book defines detection for an error correcting code (an isometry); the property (4.30) is stated here for any linear map $V$, and the theorems that use it state the isometry where the book has it. Since $\mathbb 1\in\mathfrak E(Z)$, (4.30) forces $V^*V=\omega(\mathbb 1)\mathbb 1$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (4.30), p. 52

import Mathlib
import Definitions.hex_57.hex_04.Def_KeylQIT_GraphCodes_errorSpace

/-!
# Detection of an error configuration — Keyl, arXiv:quant-ph/0202122v1, (4.30), p. 52

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, p. 52 (PDF 53):
"We say that an error correcting code `V : 𝓗₁^{⊗N} → 𝓗₁^{⊗M}` *detects* the *error configuration*
`Z ⊂ Y` if `⟨Vψ, FVφ⟩ = ω(F)⟨ψ, φ⟩  ∀ F ∈ 𝔈(Z)` (4.30) holds", where `ω(F)` does not depend on
`ψ, φ` (as in (4.27)).

Encoding: `V` is a matrix from `(ℂ^d)^{⊗N}` (basis `Fin N → Fin d`) to `(ℂ^d)^{⊗M}` (basis
`Fin M → Fin d`); `⟨x, y⟩ = Σ_i conj(x_i) y_i` (conjugate-linear in the first slot);
`Z : Finset (Fin M)` is the configuration of factor positions (see `errorSpace`). The property (4.30)
is stated for any linear map `V`; for the codes of this section `V` is an isometry (and (4.30) with
`F = 𝟙 ∈ 𝔈(Z)` forces `V^*V` to be a multiple of `𝟙`).
-/

namespace KeylQIT.GraphCodes

open Matrix

/-- `V` *detects* the error configuration `Z` (4.30): for every `F ∈ 𝔈(Z)` there is a number `ω(F)`,
independent of `ψ, φ`, with `⟨Vψ, FVφ⟩ = ω(F)⟨ψ, φ⟩` for all `ψ, φ ∈ (ℂ^d)^{⊗N}`. -/
def Detects {d N M : ℕ} (V : Matrix (Fin M → Fin d) (Fin N → Fin d) ℂ) (Z : Finset (Fin M)) :
    Prop :=
  ∀ F ∈ errorSpace d M Z, ∃ ω : ℂ, ∀ ψ φ : (Fin N → Fin d) → ℂ,
    star (V *ᵥ ψ) ⬝ᵥ (F *ᵥ (V *ᵥ φ)) = ω * (star ψ ⬝ᵥ φ)

end KeylQIT.GraphCodes


