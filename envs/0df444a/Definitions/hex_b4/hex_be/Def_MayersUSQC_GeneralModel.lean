-- Prove2me | Definitions.hex_b4.hex_be.Def_MayersUSQC_GeneralModel
-- name    : MayersUSQC_GeneralModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:37.041281+00:00
-- url     : https://prove2.me/theorems/b4be7dbc-1ac0-5127-a3e6-916193753e2a
-- title:
--   The general model of a protocol: tape, conditioned POVMs, views, C1, C2, $p(c{:}q)$, $\rho_{c|q}$ and the extended formalism
-- statement:
--   A protocol is modelled (Section 3.4) by a finite set $\hat C$ of tapes $\hat c$ with prior $p(\hat c)$, a finite-dimensional space $H^Q$, a pure initial state $\Psi(\hat c)$ (a unit vector) and, for each $\hat c$, a POVM $E_{\hat q|\hat c}$ on $H^Q$; then $p(\hat c,\hat q)=p(\hat c)\operatorname{Tr}_Q(E_{\hat q|\hat c}|\Psi(\hat c)\rangle\langle\Psi(\hat c)|)$ (8). A view $v=(c,q)$ has $q=q(\hat c,\hat q)$ and $c=c(\hat c,q)$ (condition C1). Condition C2: $E_{q|\hat c}=\sum_{\hat q\mid q(\hat c,\hat q)=q}E_{\hat q|\hat c}$ depends on $\hat c$ only through $c=c(\hat c,q)$, equal to $E_{q|c}$.
--
--   * $p(v)=\sum_{\hat c,\hat q\mid v(\hat c,\hat q)=v}p(\hat c)\operatorname{Tr}_Q(E_{\hat q|\hat c}|\Psi(\hat c)\rangle\langle\Psi(\hat c)|)$ (11);
--   * $p(c{:}q)=\sum_{\hat c\mid c(\hat c,q)=c}p(\hat c)$ (Definition 4) and $\rho_{c|q}=p(c{:}q)^{-1}\sum_{\hat c\mid c(\hat c,q)=c}p(\hat c)|\Psi(\hat c)\rangle\langle\Psi(\hat c)|$ (10);
--   * extended formalism (3.4.2): $H^C=\mathbb C^{\hat C}$, $P_{\hat c}$ the projection on $|\hat c\rangle$, $\rho=\sum_{\hat c}p(\hat c)|\hat c\rangle\langle\hat c|\otimes|\Psi(\hat c)\rangle\langle\Psi(\hat c)|$, $E_{\hat v}=P_{\hat c}\otimes E_{\hat q|\hat c}$, $E_v=\sum_{\hat v\mid v(\hat v)=v}E_{\hat v}$ (rule (7)) and $P_{c|q}=\sum_{\hat c\mid c(\hat c,q)=c}P_{\hat c}$.
--
--   **Formalization Note** C1 is built into the types (`cv : Ĉ → Q → C`); C2 is the predicate `IsC2 E'` with the witness $E'_{q|c}$. With $p(c{:}q)=0$, `rhoCQ` is $0$ (Lean's $0^{-1}=0$); the theorems that use it assume $p(c{:}q)>0$.
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Sections 3.3–3.4.2 and Definition 4, pp. 362–367

import Mathlib
import Definitions.hex_28.hex_f5.Def_MayersUSQC_BB84

/-!
# The general model of a protocol (Section 3.4) and the extended operator formalism (3.4.2)

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Sections 3.3–3.4.2 and Definition 4, pp. 362–367.

* `Ĉ` (`Ch`): the classical random tape `ĉ`, with prior `p(ĉ)`.
* `H^Q = ℂ^{dQ}`: the quantum registers, finite-dimensional (Section 3.3); `Ψ(ĉ)` the pure initial
  state prepared in view of `ĉ`.
* `E_{q̂|ĉ}`: the conditioned POVM with outcomes `q̂ ∈ Q̂` executed on `H^Q` in view of `ĉ`;
  `p(ĉ, q̂) = p(ĉ) Tr_Q(E_{q̂|ĉ} |Ψ(ĉ)⟩⟨Ψ(ĉ)|)` (8).
* A view `v = (c, q)` is given by `q = q(ĉ, q̂)` and `c = c(ĉ, q)`. Typing `c` on `(ĉ, q)` is
  condition C1 (p. 364). Condition C2 is `IsC2`.
-/

namespace MayersUSQC

open scoped Kronecker ComplexOrder

/-- Section 3.4 (p. 364): the general model of a protocol with a view `v = (c, q)` satisfying C1. -/
structure GeneralModel (Ch Qh Q C dQ : Type*) [Fintype Ch] [Fintype Qh] [Fintype dQ]
    [DecidableEq dQ] where
  /-- The prior `p(ĉ)` of the random tape. -/
  prior : Ch → ℝ
  prior_nonneg : ∀ c, 0 ≤ prior c
  prior_sum : ∑ c, prior c = 1
  /-- The pure initial state `|Ψ(ĉ)⟩` on `H^Q`. -/
  psi : Ch → dQ → ℂ
  psi_norm : ∀ c, ∑ i, ‖psi c i‖ ^ 2 = 1
  /-- The conditioned POVM `E_{q̂|ĉ}` on `H^Q`. -/
  povm : Ch → Qh → Matrix dQ dQ ℂ
  povm_isPOVM : ∀ c, IsPOVM (povm c)
  /-- `q = q(ĉ, q̂)`. -/
  qv : Ch → Qh → Q
  /-- `c = c(ĉ, q)`: depends on `q̂` only via `q` (condition C1). -/
  cv : Ch → Q → C

namespace GeneralModel

variable {Ch Qh Q C dQ : Type*} [Fintype Ch] [Fintype Qh] [Fintype dQ] [DecidableEq dQ]
  [DecidableEq Q] [DecidableEq C] (M : GeneralModel Ch Qh Q C dQ)

/-- Condition C2 (p. 364), with witness `E'`: `E_{q|ĉ} = Σ_{q̂ | q(ĉ, q̂) = q} E_{q̂|ĉ}` depends on
`ĉ` only via `c = c(ĉ, q)`, and equals `E'_{q|c}`. -/
def IsC2 (E' : C → Q → Matrix dQ dQ ℂ) : Prop :=
  ∀ (ch : Ch) (q : Q), ∑ qh ∈ Finset.univ.filter (fun qh => M.qv ch qh = q), M.povm ch qh =
    E' (M.cv ch q) q

/-- Eq. (11) (p. 365): `p(v) = p(c, q) = Σ_{ĉ, q̂ | v(ĉ, q̂) = v} p(ĉ) Tr_Q(E_{q̂|ĉ} |Ψ(ĉ)⟩⟨Ψ(ĉ)|)`,
the probability of the view `v = (c, q)`. -/
noncomputable def probView (c : C) (q : Q) : ℝ :=
  ∑ ch, ∑ qh, if M.cv ch (M.qv ch qh) = c ∧ M.qv ch qh = q then
    M.prior ch * (Matrix.trace (M.povm ch qh * pureState (M.psi ch))).re else 0

/-- Definition 4 (p. 365): `p(c:q) = Σ_{ĉ | c(ĉ, q) = c} p(ĉ)`. -/
noncomputable def pcq (c : C) (q : Q) : ℝ :=
  ∑ ch ∈ Finset.univ.filter (fun ch => M.cv ch q = c), M.prior ch

/-- Eq. (10) (p. 365): `ρ_{c|q} = p(c:q)^{−1} Σ_{ĉ | c(ĉ, q) = c} p(ĉ) |Ψ(ĉ)⟩⟨Ψ(ĉ)|`. -/
noncomputable def rhoCQ (c : C) (q : Q) : Matrix dQ dQ ℂ :=
  ((M.pcq c q)⁻¹ : ℂ) • ∑ ch ∈ Finset.univ.filter (fun ch => M.cv ch q = c),
    (M.prior ch : ℂ) • pureState (M.psi ch)

variable [DecidableEq Ch]

/-- Section 3.4.2 (p. 366): `P_ĉ`, the projection on the classical state `|ĉ⟩^C` of `H^C = ℂ^Ĉ`. -/
def projC (ch : Ch) : Matrix Ch Ch ℂ := Matrix.single ch ch 1

/-- Section 3.4.2 (p. 366): the initial density matrix `ρ = Σ_ĉ p(ĉ) |ĉ⟩⟨ĉ| ⊗ |Ψ(ĉ)⟩⟨Ψ(ĉ)|` on
`H^C ⊗ H^Q`. -/
noncomputable def rhoExt : Matrix (Ch × dQ) (Ch × dQ) ℂ :=
  ∑ ch, (M.prior ch : ℂ) • (projC ch ⊗ₖ pureState (M.psi ch))

/-- Section 3.4.2 (p. 366): the POVM element `E_v̂ = P_ĉ E_{q̂|ĉ}` of the global outcome
`v̂ = (ĉ, q̂)` on `H^C ⊗ H^Q`. -/
def povmExtHat (ch : Ch) (qh : Qh) : Matrix (Ch × dQ) (Ch × dQ) ℂ :=
  projC ch ⊗ₖ M.povm ch qh

/-- Section 3.3, rule (7), and Section 3.4.2 (p. 366): the POVM element of the view
`v = (c, q)`, `E_v = Σ_{v̂ | v(v̂) = v} E_v̂`. -/
noncomputable def povmExt (c : C) (q : Q) : Matrix (Ch × dQ) (Ch × dQ) ℂ :=
  ∑ ch, ∑ qh, if M.cv ch (M.qv ch qh) = c ∧ M.qv ch qh = q then M.povmExtHat ch qh else 0

/-- Proposition 3 (p. 366): `P_{c|q} = Σ_{ĉ | c(ĉ, q) = c} P_ĉ`. -/
def projCQ (c : C) (q : Q) : Matrix Ch Ch ℂ :=
  ∑ ch ∈ Finset.univ.filter (fun ch => M.cv ch q = c), projC ch

end GeneralModel

end MayersUSQC


