-- Prove2me | Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder
-- name    : StatDiscrimInfo_LROrder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:56.237503+00:00
-- url     : https://prove2.me/theorems/4a5dd6b0-1d64-5875-865e-fdc40f7028b1
-- title:
--   The likelihood-ratio order ≿_LR (Section 2, p. 8)
-- statement:
--   **Likelihood-ratio order** (Section 2, p. 8). $q'\succsim_{LR}q$ if $q(\theta)q'(\theta')\ge q(\theta')q'(\theta)$ whenever $\theta'>\theta$. The population is under-perceived if $p\succsim_{LR}q$ and over-perceived if $q\succsim_{LR}p$. `LRge q' q` is $q'\succsim_{LR}q$.
--
--   **Formalization Note.** A local definition: the platform's likelihood-ratio orders (Bäuerle–Rieder, MDPFinance) are stated for measures with densities or for functions on $\mathbb R$ and are not the same object.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_de.hex_1b.Def_StatDiscrimInfo_FullSupportDist

namespace StatDiscrimInfo

/-- The **likelihood-ratio order** (arXiv:2508.20053v3, Section 2, p. 8): `q' ≿_LR q` ("`q'` is more
favorable than `q`") if `q(θ) q'(θ') ⩾ q(θ') q'(θ)` whenever `θ' > θ`. The population is
*under-perceived* if `p ≿_LR q` and *over-perceived* if `q ≿_LR p`.
`LRge q' q` is `q' ≿_LR q`. -/
def LRge {Θ : Type*} [Fintype Θ] [LinearOrder Θ] (q' q : FullSupportDist Θ) : Prop :=
  ∀ θ θ' : Θ, θ < θ' → q.prob θ' * q'.prob θ ≤ q.prob θ * q'.prob θ'

end StatDiscrimInfo


