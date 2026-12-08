-- Prove2me | Definitions.hex_bc.hex_0e.Def_LeftoverQKD_Protocol
-- name    : LeftoverQKD_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:23.893564+00:00
-- url     : https://prove2.me/theorems/bc0ea811-9af7-517b-a753-d4f7b75616c8
-- title:
--   Max-entropy ([TL17] convention), the classical sampling model, $H_*(\nu,t)$ (7) and the [TL17] protocol interface of Appendix B
-- statement:
--   The paper refers to [TL17] for the protocol and reproduces only the steps of its proof (p. 22). These definitions are the interface those steps use.
--
--   **Max-entropy** (the [TL17]/[Tom16] convention the paper inherits; not printed in the paper): $H_{\max}(A|B)_\rho=\sup_{\sigma_B}\log_2\|\sqrt{\rho_{AB}}\sqrt{I_A\otimes\sigma_B}\|_1^2$ over states $\sigma_B$, and $H^\varepsilon_{\max}(A|B)_\rho=\inf\{H_{\max}(A|B)_{\rho'}:\rho'\ge0,\ \operatorname{Tr}\rho'\le1,\ P(\rho,\rho')\le\varepsilon\}$.
--
--   **Classical sampling model.** Alice's and Bob's outcomes $(A,B)\in\{0,1\}^m\times\{0,1\}^m$ have an arbitrary joint law; the test set $\Pi$ is a uniform $k$-subset independent of them; $\mathrm{pe}$ is the event that the test error rate $\frac1k|\{i\in\Pi:A_i\ne B_i\}|$ is below $Q_{\mathrm{tol}}$; $X,Y$ are the strings of $A,B$ on the key rounds $[m]\setminus\Pi$ in increasing order; $\sigma_{XY\wedge\mathrm{pe}}$ is the classical operator with diagonal $\Pr[\mathrm{pe}\wedge X=x\wedge Y=y]$ (Table 3: restriction to an event, with trace its probability).
--
--   $H_*(\nu,t)=n[1-h(Q_{\mathrm{tol}}+\nu)]-\mathrm{leak}_{\mathrm{ec}}-t$ (7), with $h$ the base-2 binary entropy (the published `WildeQIT.binaryEntropy`).
--
--   **Entropic uncertainty relation** [TL17, Corollary 5] for ideal BB84 measurements ($c=\tfrac12$), as a property of a CQ branch $\sigma_{XE\wedge\mathrm{pe}}$ and the sampling model: $H^\varepsilon_{\min}(X|E\wedge\mathrm{pe})_\sigma+H^\varepsilon_{\max}(X|Y\wedge\mathrm{pe})_\sigma\ge n$ for every $0\le\varepsilon<\sqrt{\Pr[\mathrm{pe}]}$.
--
--   **Error correction and verification.** Classical syndrome and tag registers $C,T$: $\sigma'_{XECT}=\sum_{x,c,\tau}|x\rangle\langle x|\otimes\sigma'^{x,c,\tau}_E\otimes|c\rangle\langle c|\otimes|\tau\rangle\langle\tau|$ with $\sum_{c,\tau}\sigma'^{x,c,\tau}_E=\sigma^x_E$, and an accepted branch $\sigma'_{XECT\wedge\mathrm{pass}}$, a CQ operator with $0\le\sigma'_{\wedge\mathrm{pass}}\le\sigma'_{XECT}$.
--
--   **Formalization Note.** $H_{\max}$, $H^\varepsilon_{\max}$ are `EReal`-valued. The key rounds are relabelled to `Fin n` by `Finset.orderEmbOfFin`. The restriction to `pass` is any CQ operator between $0$ and $\sigma'_{XECT}$ in the Loewner order; restricting $\sigma'$ to an event of a classical register that is then traced out gives exactly such operators, and every such operator arises this way.
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Section II.B, Eq. (7), p. 5; Appendix B, Table 3, Propositions 10, 11, pp. 22–24

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-!
# Max-entropy and the interface of the [TL17] BB84 protocol used in Appendix B

Tan, Regula, Tomamichel, arXiv:2609.38306v1, Section II.B, Eq. (7), p. 5; Appendix B, Table 3,
Propositions 10 and 11 and the proof of Theorem 2, pp. 22–24.

The paper does not reproduce the protocol ("We follow the security proof of [TL17], to which we
refer for the formal description of the protocol", p. 22). These definitions are the interface its
proofs use.

* **Max-entropy** (the [TL17]/[Tom16] convention the paper inherits, App. A.1 "consistent with
  [TL17]"; not printed in the paper): `H_max(A|B)_ρ = sup_{σ_B ≥ 0, Tr σ_B = 1}
  log₂ ‖√ρ_AB √(I_A ⊗ σ_B)‖₁²`, and `H^ε_max(A|B)_ρ = inf{H_max(A|B)_ρ' : ρ' ≥ 0, Tr ρ' ≤ 1,
  P(ρ, ρ') ≤ ε}`.
* **Classical sampling model.** Of `m = k + n` rounds, Alice's and Bob's binary outcomes
  `(A, B) ∈ {0,1}^m × {0,1}^m` have an arbitrary joint law `P`; the test set `Π` is a uniform
  `k`-subset independent of them. `pe` is the event that the test error rate
  `(1/k) |{i ∈ Π : A_i ≠ B_i}|` is `< Q_tol`. `X`, `Y` are the strings of `A`, `B` on the `n` key
  rounds `[m] ∖ Π` (in increasing order). `σ_{XY∧pe}` is the classical subnormalised operator with
  diagonal `Pr[pe ∧ X = x ∧ Y = y]` (Table 3: "restriction of ρ to the event A, with trace Pr[A]").
* `H_*(ν, t) = n[1 − h(Q_tol + ν)] − leak_ec − t` (7), with `h` the binary entropy, base two (the
  published `WildeQIT.binaryEntropy`).
* **Entropic uncertainty relation** ([TL17, Corollary 5] for ideal BB84 measurements, `c = ½`,
  `log₂(1/c) = 1`), as a property of the CQ branch `σ_{XE∧pe}` and the sampling model:
  `H^ε_min(X|E∧pe)_σ + H^ε_max(X|Y∧pe)_σ ≥ n` for every `0 ≤ ε < √Pr[pe]`.
* **Error correction and verification.** A syndrome register `C` and a tag register `T`, classical,
  whose `XE` marginal is `σ_{XE∧pe}`: `σ'_{XECT} = Σ_{x,c,τ} |x⟩⟨x| ⊗ σ'^{x,c,τ}_E ⊗ |c⟩⟨c| ⊗ |τ⟩⟨τ|`
  with `Σ_{c,τ} σ'^{x,c,τ}_E = σ^x_E`; the accepted branch `σ'_{XECT∧pass}` is a CQ operator with
  `0 ≤ σ'_{∧pass} ≤ σ'_{XECT}` (restriction to the event `pass`).

**Formalization Note.** `H_max` and `H^ε_max` are `EReal`-valued (`log₂ 0 = −∞`; `sup ∅ = ⊥`,
`inf ∅ = ⊤`). The relabelling of the key rounds to `Fin n` is `Finset.orderEmbOfFin`. The
restriction to `pass` is any CQ operator between `0` and `σ'_{XECT}` in the Loewner order: every
restriction of `σ'` to an event of a classical register that is traced out has this form, and
every such operator arises in this way.
-/

/-- **Max-entropy** `H_max(A|B)_ρ = sup_{σ_B state} log₂ ‖√ρ_AB √(I_A ⊗ σ_B)‖₁²` ([TL17], [Tom16]
convention; `EReal`-valued). -/
noncomputable def maxEntropy {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨆ (σ : Matrix B B ℂ) (_ : IsState σ),
    log2E (ENNReal.ofReal
      (WildeQIT.traceNorm (CFC.sqrt ρ * CFC.sqrt ((1 : Matrix A A ℂ) ⊗ₖ σ)) ^ 2))

/-- **Smooth max-entropy** `H^ε_max(A|B)_ρ = inf{H_max(A|B)_ρ' : ρ' subnormalised, P(ρ, ρ') ≤ ε}`. -/
noncomputable def smoothHmax {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ε : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨅ (ρ' : Matrix (A × B) (A × B) ℂ) (_ : IsSubnorm ρ' ∧ purifiedDist ρ ρ' ≤ ε), maxEntropy ρ'

/-- The string of `A` on the key rounds `[m] ∖ Π`, relabelled to `Fin n` in increasing order. -/
def keyPart {k n : ℕ} (A : Fin (k + n) → Bool) (s : KSub k n) : Fin n → Bool :=
  fun j => A ((s.1ᶜ).orderEmbOfFin (by rw [Finset.card_compl, s.2, Fintype.card_fin]; omega) j)

/-- The joint law of Alice's and Bob's outcomes `(A, B)` (arbitrary law `P`) and the independent
uniform test set `Π`. -/
noncomputable def samplingLaw {k n : ℕ}
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool))) :
    PMF (((Fin (k + n) → Bool) × (Fin (k + n) → Bool)) × KSub k n) :=
  P.bind fun ab => (uniformSubset k n).map fun s => (ab, s)

/-- The event `pe`: the test error rate `(1/k) |{i ∈ Π : A_i ≠ B_i}|` is below `Q_tol`. -/
def peEvent {k n : ℕ} (Qtol : ℝ)
    (w : ((Fin (k + n) → Bool) × (Fin (k + n) → Bool)) × KSub k n) : Prop :=
  (errCount (fun i => w.1.1 i != w.1.2 i) w.2.1 : ℝ) / k < Qtol

/-- `Pr[pe]`. -/
noncomputable def peProb {k n : ℕ} (Qtol : ℝ)
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool))) : ℝ≥0∞ :=
  (samplingLaw P).toOuterMeasure {w | peEvent Qtol w}

/-- The classical subnormalised branch `σ_{XY∧pe}`: diagonal with entries
`Pr[pe ∧ X = x ∧ Y = y]`, `X`, `Y` the key-round strings of Alice and Bob. -/
noncomputable def peState {k n : ℕ} (Qtol : ℝ)
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool))) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.diagonal fun xy => ((((samplingLaw P).toOuterMeasure
    {w | peEvent Qtol w ∧ keyPart w.1.1 w.2 = xy.1 ∧ keyPart w.1.2 w.2 = xy.2}).toReal : ℝ) : ℂ)

/-- `H_*(ν, t) = n[1 − h(Q_tol + ν)] − leak_ec − t` (7). -/
noncomputable def hStar (n : ℕ) (Qtol leak ν : ℝ) (t : ℕ) : ℝ :=
  n * (1 - WildeQIT.binaryEntropy (Qtol + ν)) - leak - t

/-- **Entropic uncertainty relation** [TL17, Corollary 5] for ideal BB84 measurements (`c = ½`), as
a hypothesis on the CQ branch `σ_{XE∧pe}` (blocks `σ^x_E`) and the sampling model `P`:
`H^ε_min(X|E∧pe)_σ + H^ε_max(X|Y∧pe)_σ ≥ n log₂(1/c) = n` for every `0 ≤ ε < √Pr[pe]`. -/
def EURHolds {k n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (Qtol : ℝ)
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool)))
    (σ : (Fin n → Bool) → Matrix E E ℂ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < Real.sqrt (peProb Qtol P).toReal →
    ((n : ℝ) : EReal) ≤ smoothHmin ε (cqOp σ) + smoothHmax ε (peState Qtol P)

/-- The blocks `σ'^x_{ECT} = Σ_{c,τ} σ'^{x,c,τ}_E ⊗ |c⟩⟨c| ⊗ |τ⟩⟨τ|` of the state after error
correction and verification, classical on the syndrome `C` and the tag `T`. -/
noncomputable def ecBlocks {X E C T : Type} [DecidableEq C] [DecidableEq T]
    (σ' : X → C → T → Matrix E E ℂ) (x : X) : Matrix (E × C × T) (E × C × T) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then σ' x p.2.1 p.2.2 p.1 q.1 else 0

/-- Error correction and verification on the branch `σ_{XE∧pe}`: `σ'^{x,c,τ}_E ≥ 0` with
`Σ_{c,τ} σ'^{x,c,τ}_E = σ^x_E` (the `XE` marginal is `σ_{XE∧pe}`), and the accepted branch
`σ'_{XECT∧pass}` (blocks `σpass x`) is a CQ operator with `0 ≤ σ'_{∧pass} ≤ σ'_{XECT}`. -/
def IsECVerification {X E C T : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T]
    (σ : X → Matrix E E ℂ) (σ' : X → C → T → Matrix E E ℂ)
    (σpass : X → Matrix (E × C × T) (E × C × T) ℂ) : Prop :=
  (∀ x c τ, (σ' x c τ).PosSemidef) ∧ (∀ x, ∑ c, ∑ τ, σ' x c τ = σ x) ∧
    (∀ x, (σpass x).PosSemidef) ∧ cqOp σpass ≤ cqOp (ecBlocks σ')

end LeftoverQKD


