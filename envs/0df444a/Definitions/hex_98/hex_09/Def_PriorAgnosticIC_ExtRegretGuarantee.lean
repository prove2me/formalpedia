-- Prove2me | Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
-- name    : PriorAgnosticIC_ExtRegretGuarantee
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:15.961337+00:00
-- url     : https://prove2.me/theorems/9809a064-a764-583e-9709-f14d781580bc
-- title:
--   Expected weighted external and swap regret guarantees of a bandit algorithm
-- statement:
--   The expected $\mathcal D$-weighted external (swap) regret of an algorithm against a fixed reward sequence $u$ is $\sum_I \Pr_{\mathcal A}(I\mid u)\,\mathrm{Reg}_{\mathcal D}(u,I)$ (resp. $\mathrm{SReg}$). The algorithm guarantees expected $\mathcal D$-weighted external (swap) regret $R$ when this is at most $R$ for every reward sequence $u\in([0,1]^A)^T$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Theorems 4.1-4.2, Lemmas 4.5-4.6, pp. 15-17 (PDF 15-17)

import Mathlib
import Definitions.hex_ca.hex_d0.Def_PriorAgnosticIC_BanditAlg
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret

set_option autoImplicit false

namespace PriorAgnosticIC

/-- Expected `D`-weighted external regret of `alg` played compliantly against the fixed reward
sequence `u`: `E_alg[Reg_D] = Σ_I Pr_alg(I | u) · Reg_D(u, I)`. -/
noncomputable def expExtRegret {A : Type*} [Fintype A] [Nonempty A] {T : ℕ} (alg : BanditAlg A)
    (D : Fin T → ℝ) (u : Fin T → A → ℝ) : ℝ :=
  ∑ I : Fin T → A, seqProb alg u I * extRegret D u I

/-- Expected `D`-weighted swap regret of `alg` played compliantly against the fixed reward
sequence `u`. -/
noncomputable def expSwapRegret {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (alg : BanditAlg A) (D : Fin T → ℝ) (u : Fin T → A → ℝ) : ℝ :=
  ∑ I : Fin T → A, seqProb alg u I * swapRegret D u I

/-- "`alg` **guarantees expected `D`-weighted external regret `R`**": for every reward sequence
`u ∈ ([0,1]^A)^T`, the expected `D`-weighted external regret of compliant play is at most `R`.

arXiv:2602.20465v1, Theorem 4.2 and Lemmas 4.5-4.6, pp. 15-17 (PDF 15-17).

**Formalization Note.** The guarantee is required against every reward sequence fixed in advance
(oblivious); the paper's guarantee against adaptive adversaries implies it. -/
def ExtRegretGuarantee {A : Type*} [Fintype A] [Nonempty A] {T : ℕ} (alg : BanditAlg A)
    (D : Fin T → ℝ) (R : ℝ) : Prop :=
  ∀ u : Fin T → A → ℝ, (∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1) → expExtRegret alg D u ≤ R

/-- "`alg` **guarantees expected `D`-weighted swap regret `R`**": for every reward sequence
`u ∈ ([0,1]^A)^T`, the expected `D`-weighted swap regret of compliant play is at most `R`.

arXiv:2602.20465v1, Theorem 4.1, p. 16 (PDF 16). -/
def SwapRegretGuarantee {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (alg : BanditAlg A) (D : Fin T → ℝ) (R : ℝ) : Prop :=
  ∀ u : Fin T → A → ℝ, (∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1) → expSwapRegret alg D u ≤ R

end PriorAgnosticIC


