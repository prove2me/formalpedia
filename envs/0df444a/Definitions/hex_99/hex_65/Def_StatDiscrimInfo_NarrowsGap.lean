-- Prove2me | Definitions.hex_99.hex_65.Def_StatDiscrimInfo_NarrowsGap
-- name    : StatDiscrimInfo_NarrowsGap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:57.382269+00:00
-- url     : https://prove2.me/theorems/9965407a-46d4-506d-9aa1-421662514ddc
-- title:
--   The pay-gap narrowing inequality (⋆) (Proposition 1, p. 22)
-- statement:
--   **Inequality (⋆)** (p. 22). For populations $I$, $J$ with common skill distribution $p$ and common signal structure $\langle S,\pi\rangle$, $\langle S',\pi'\rangle$ narrows the pay gap if $W_A(p,q_I,\langle S',\pi'\rangle)-W_A(p,q_J,\langle S',\pi'\rangle)\le W_A(p,q_I,\langle S,\pi\rangle)-W_A(p,q_J,\langle S,\pi\rangle)$.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, inequality (⋆), p. 22 (PDF 22)

import Mathlib
import Definitions.hex_02.hex_d4.Def_StatDiscrimInfo_AvgPay

namespace StatDiscrimInfo

/-- The **pay-gap narrowing inequality (⋆)** (arXiv:2508.20053v3, Proposition 1, p. 22): for two
populations `I`, `J` with common skill distribution `p` and common signal structure `⟨S,π⟩`,
perceptions `q_I`, `q_J`, a signal structure `⟨S',π'⟩` narrows the pay gap if
`W_A(p, q_I, ⟨S',π'⟩) − W_A(p, q_J, ⟨S',π'⟩) ⩽ W_A(p, q_I, ⟨S,π⟩) − W_A(p, q_J, ⟨S,π⟩)`. -/
def NarrowsGap {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']
    (A : Firm Θ) (p qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (σ' : SignalStructure Θ S') : Prop :=
  avgPay A p qI σ' - avgPay A p qJ σ' ≤ avgPay A p qI σ - avgPay A p qJ σ

end StatDiscrimInfo


