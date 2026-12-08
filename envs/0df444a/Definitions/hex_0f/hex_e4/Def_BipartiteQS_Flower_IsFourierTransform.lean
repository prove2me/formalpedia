-- Prove2me | Definitions.hex_0f.hex_e4.Def_BipartiteQS_Flower_IsFourierTransform
-- name    : BipartiteQS_Flower_IsFourierTransform
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:34.25689+00:00
-- url     : https://prove2.me/theorems/0fe48995-9f23-527e-bb69-15389d48e67e
-- title:
--   Fourier transform U of a finite abelian group labelling the basis (Lemma 4.22)
-- statement:
--   Let $G$ be a finite abelian group labelling an orthonormal basis $\{|g\rangle\}$ of $\mathbb C^{G}$, $d=|G|$. A matrix $U$ is a Fourier transform of $G$ when there is a bijection $g\mapsto\chi_g$ of $G$ onto its characters $\chi:G\to\mathbb C^\times$ with $U|g\rangle=d^{-1/2}\sum_h\chi_g(h)|h\rangle$, i.e. $U_{hg}=\chi_g(h)/\sqrt d$. For $G=\mathbb Z_d$, $\chi_g(h)=e^{2\pi i gh/d}$ gives the discrete Fourier transform of dimension $d$; for $G=\mathbb Z_2^\ell$, $\chi_g(h)=(-1)^{g\cdot h}$ gives $H^{\otimes\ell}$ (Lemma 4.22, p. 144).
--
--   **Formalization Note** The bijection is not required to be a group isomorphism, so relabellings of the columns of the Fourier transform are included; the lemma and corollaries that use this definition depend only on the set of columns.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 4.22, p. 144

import Mathlib

/-!
# Fourier transform of a finite abelian group (Christandl 2006, §4.3.1, Lemma 4.22, p. 144)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1. The basis `{|g⟩}` of `H ≅ ℂ^d` is labelled by a finite abelian group
`G` with `|G| = d` (the thesis: `Z_d`, "more generally ... any finite Abelian group labeling the
ensemble E_0", e.g. `Z_2^ℓ` with `U = H^{⊗ℓ}`).
-/

namespace BipartiteQS.Flower

/-- Lemma 4.22, p. 144 (PDF 171): `U` is a Fourier transform of the finite abelian group `G`
labelling the computational basis: there is a bijection `g ↦ χ_g` of `G` onto its characters
`G → ℂ` with `U|g⟩ = |G|^{-1/2} Σ_h χ_g(h) |h⟩`, i.e. `U h g = χ_g(h) / √|G|`.
For `G = ZMod d` and `χ_g(h) = e^{2πi gh/d}` this is the discrete Fourier transform of
dimension `d`; for `G = (ZMod 2)^ℓ` and `χ_g(h) = (-1)^{g·h}` it is `H^{⊗ℓ}`. The bijection
need not be a group isomorphism: any relabelling of the character basis is allowed. -/
def IsFourierTransform {G : Type} [AddCommGroup G] [Fintype G] (U : Matrix G G ℂ) : Prop :=
  ∃ e : G ≃ AddChar G ℂ, ∀ h g : G,
    U h g = e g h / ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)

end BipartiteQS.Flower


