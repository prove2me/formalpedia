-- Prove2me | Definitions.hex_dd.hex_3d.Def_InfoCausalityTLM_Information
-- name    : InfoCausalityTLM_Information
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:31.384899+00:00
-- url     : https://prove2.me/theorems/dd3d179e-076f-5bfd-8948-210efe60f0e3
-- title:
--   Shannon mutual information $I(X;Y)$ and conditional mutual information $I(X;Y\mid Z)$ of a finite joint law (bits)
-- statement:
--   For a joint law $p(x,y)$ on a product of finite sets, the **Shannon mutual information** is
--
--   $$
--   I(X;Y)=H(X)+H(Y)-H(X,Y),
--   $$
--
--   and for a joint law $p(x,y,z)$ the **conditional mutual information** is
--
--   $$
--   I(X;Y\mid Z)=H(X,Z)+H(Y,Z)-H(X,Y,Z)-H(Z)=\sum_z p(z)\,I(X;Y\mid Z=z),
--   $$
--
--   where $H$ is the Shannon entropy (in bits) of the corresponding marginal law. These are the information quantities of the information causality inequality (2) and of its entropic expansions (A1)–(A3).
--
--   **Formalization Note** $H$ is the published `FuchsVdGraaf.entropy` $-\sum p\log_2 p$ on real-valued functions of a finite type; marginals are partial sums. The functions are applied only to genuine probability laws (the protocol law of a non-signaling box).
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eq. (2), p. 2; Eqs. (A1)–(A3), p. 5

import Mathlib
import Definitions.hex_0a.hex_1a.Def_FuchsVdGraaf_entropy

/-!
# Shannon mutual information and conditional mutual information of a finite joint law

Gachechiladze and Miklin, *Information Causality Characterizes the Set of Quantum Correlations in
the Simplest Bell Scenario*, arXiv:2609.10508v1, Eq. (2), p. 2, and Eqs. (A1)–(A3), p. 5:
`I(·;·)` is the Shannon mutual information, `I(·;·|·)` the conditional mutual information.

Entropies are the published `FuchsVdGraaf.entropy` (`H(p) = −∑ p log₂ p`, bits, `0 log 0 = 0`)
of real-valued functions on finite types, read as probability vectors.
-/

namespace InfoCausalityTLM

/-- Shannon mutual information (bits) `I(X;Y) = H(X) + H(Y) − H(X,Y)` of a joint law
`p x y = Pr(X = x, Y = y)` on a product of finite types; `H(X)` and `H(Y)` are the entropies of the
marginals. -/
noncomputable def mutualInfo {α β : Type} [Fintype α] [Fintype β] (p : α → β → ℝ) : ℝ :=
  FuchsVdGraaf.entropy (fun a => ∑ b, p a b) + FuchsVdGraaf.entropy (fun b => ∑ a, p a b)
    - FuchsVdGraaf.entropy (fun ab : α × β => p ab.1 ab.2)

/-- Shannon conditional mutual information (bits)
`I(X;Y|Z) = H(X,Z) + H(Y,Z) − H(X,Y,Z) − H(Z)` of a joint law `p x y z = Pr(X = x, Y = y, Z = z)`
on a product of finite types. It equals `∑_z Pr(Z = z) I(X;Y|Z = z)`, the form used in Eq. (A2). -/
noncomputable def condMutualInfo {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → β → γ → ℝ) : ℝ :=
  FuchsVdGraaf.entropy (fun ac : α × γ => ∑ b, p ac.1 b ac.2)
    + FuchsVdGraaf.entropy (fun bc : β × γ => ∑ a, p a bc.1 bc.2)
    - FuchsVdGraaf.entropy (fun abc : α × β × γ => p abc.1 abc.2.1 abc.2.2)
    - FuchsVdGraaf.entropy (fun c => ∑ a, ∑ b, p a b c)

end InfoCausalityTLM


