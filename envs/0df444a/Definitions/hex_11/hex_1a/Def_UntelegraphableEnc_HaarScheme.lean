-- Prove2me | Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme
-- name    : UntelegraphableEnc_HaarScheme
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:02:47.687403+00:00
-- url     : https://prove2.me/theorems/111a295f-7d19-5cdd-ac80-fc1ba8fa53e5
-- title:
--   Definition 7 — the rank-r Haar-measure encryption of n messages Q_{r,n}
-- statement:
--   **Definition 7.** The rank-$r$ Haar-measure encryption of $n$ messages is the QECM
--   $$\mathcal Q_{r,n}=([n],U(rn),\mu_{\mathrm{Haar}},\mathbb C^{rn},\{U\sigma_iU^*\}_{U\in U(rn),i\in[n]}),\qquad \sigma_i=\frac1r\sum_{j=ri}^{r(i+1)-1}|j\rangle\langle j| ,$$
--   i.e. $\sigma_i=\frac1r|i\rangle\langle i|\otimes I_r$. For $n=2$ it is the rank-$r$ Haar-measure encryption of a bit.
--
--   **Formalization Note** $\mu_{\mathrm{Haar}}$ is the published normalised Haar measure `QAdvFew.PoQOracle.Supplement.haarU` on the unitary group of $\mathbb C^{rn}$. The display of Definition 7 writes $\mathcal Q_{n,r}$; everywhere else the paper writes $\mathcal Q_{r,n}$ with $r$ the rank, which is the order used here.
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Definition 7, p. 12

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_da.hex_8c.Def_UntelegraphableEnc_QECM

/-!
# The rank-r Haar-measure encryption of n messages (Definition 7)

Broadbent, Culf, Rochette, arXiv:2510.00903v1, Definition 7, p. 12:
`Q_{r,n} = ([n], U(rn), µ_Haar, ℂ^{rn}, {U σ_i U*}_{U ∈ U(rn), i ∈ [n]})` with
`σ_i = (1/r) Σ_{j=ri}^{r(i+1)-1} |j⟩⟨j|` (`= (1/r)|i⟩⟨i| ⊗ I_r`). The rank-`r` Haar-measure encryption
of `2` messages is the rank-`r` Haar-measure encryption of a bit. The Haar measure is the published
normalised Haar measure `QAdvFew.PoQOracle.Supplement.haarU` on `Matrix.unitaryGroup (Fin (r*n)) ℂ`.
-/

open Matrix MeasureTheory

namespace UntelegraphableEnc

/-- The plaintext state `σ_i = (1/r) Σ_{j=ri}^{r(i+1)-1} |j⟩⟨j|` on `ℂ^{rn}` (Definition 7, p. 12):
the diagonal matrix with entry `1/r` at the indices `j` with `⌊j/r⌋ = i`. -/
noncomputable def haarSigma (r n : ℕ) (i : Fin n) : Matrix (Fin (r * n)) (Fin (r * n)) ℂ :=
  Matrix.diagonal fun j => if (j : ℕ) / r = (i : ℕ) then ((r : ℂ))⁻¹ else 0

/-- The **rank-`r` Haar-measure encryption of `n` messages** `Q_{r,n}` (Definition 7, p. 12):
messages `[n]`, keys `U ∈ U(rn)` drawn from the normalised Haar measure, codespace `ℂ^{rn}`,
ciphertexts `U σ_i U*`. -/
noncomputable def haarQECM (r n : ℕ) : QECM where
  M := Fin n
  K := Matrix.unitaryGroup (Fin (r * n)) ℂ
  π := QAdvFew.PoQOracle.Supplement.haarU (Fin (r * n))
  ι := Fin (r * n)
  σ U i := (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n i *
    star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)

end UntelegraphableEnc


