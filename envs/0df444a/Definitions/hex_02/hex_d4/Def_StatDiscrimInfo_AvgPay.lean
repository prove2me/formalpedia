-- Prove2me | Definitions.hex_02.hex_d4.Def_StatDiscrimInfo_AvgPay
-- name    : StatDiscrimInfo_AvgPay
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:55.02539+00:00
-- url     : https://prove2.me/theorems/02d4d8aa-8c7e-5bc6-bbaf-c2b599e4a6b1
-- title:
--   Posterior, individual pay w_A and average pay W_A (Section 2, p. 7)
-- statement:
--   **Posterior and pay** (Section 2, p. 7). $q_{\langle S,\pi\rangle}(\theta\mid s):=q(\theta)\pi(s\mid\theta)/\sum_{\theta'}q(\theta')\pi(s\mid\theta')$; individual pay $w_A(s,q,\langle S,\pi\rangle):=\max_{a\in A}\sum_\theta q_{\langle S,\pi\rangle}(\theta\mid s)a(\theta)$; average pay $W_A(p,q,\langle S,\pi\rangle):=\sum_\theta p(\theta)\sum_s\pi(s\mid\theta)w_A(s,q,\langle S,\pi\rangle)$. Pay is computed with the perception $q$ and averaged with the true $p$.
--
--   **Formalization Note.** The posterior's denominator is positive (full support of $q$ and positivity of every signal), so no division-by-zero convention is involved.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_a3.hex_26.Def_StatDiscrimInfo_Primitives
import Definitions.hex_de.hex_1b.Def_StatDiscrimInfo_FullSupportDist
import Definitions.hex_a2.hex_01.Def_StatDiscrimInfo_SignalStructure

namespace StatDiscrimInfo

variable {Θ : Type*} [Fintype Θ] {S : Type*} [Fintype S]

/-- The **posterior** (arXiv:2508.20053v3, Section 2, p. 7):
`q_⟨S,π⟩(θ|s) := q(θ)π(s|θ) / ∑_{θ'} q(θ')π(s|θ')`. The denominator is positive because `q` has
full support and every signal has positive probability under some type. -/
noncomputable def posterior (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) (θ : Θ) : ℝ :=
  q.prob θ * σ.π s θ / ∑ θ', q.prob θ' * σ.π s θ'

/-- **Individual pay** (p. 7): `w_A(s, q, ⟨S,π⟩) := max_{a ∈ A} ∑_θ q_⟨S,π⟩(θ|s) a(θ)`, the
maximized expected surplus computed with the perception `q`. -/
noncomputable def indPay (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) : ℝ :=
  A.tasks.sup' A.nonempty (fun a => ∑ θ, posterior q σ s θ * a θ)

/-- **Average pay** (p. 7): `W_A(p, q, ⟨S,π⟩) := ∑_θ p(θ) ∑_s π(s|θ) w_A(s, q, ⟨S,π⟩)`. Pay is
computed with the perception `q`; the averaging uses the true distribution `p`. -/
noncomputable def avgPay (A : Firm Θ) (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) : ℝ :=
  ∑ θ, p.prob θ * ∑ s, σ.π s θ * indPay A q σ s

end StatDiscrimInfo


