-- Prove2me | Definitions.hex_8e.hex_ef.Def_AdvFTQC_ErrorCorrection_LogicalOps
-- name    : AdvFTQC_ErrorCorrection_LogicalOps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T08:13:42.283023+00:00
-- url     : https://prove2.me/theorems/8eef2f4a-08a4-59b6-a1ee-04bab87e8e33
-- title:
--   Logical operations of Sections 5.2 and 5.8: state preparation $\bar{\mathcal O}_\alpha(1)$, $CF^{\zeta}_{\alpha,f}$ on the logical qudits, and disjoint unions of encoded codes
-- statement:
--   * **State preparation** (Lemma 5.4, Item 1): $\bar{\mathcal O}_\alpha:\mathbb C\to\mathbb C^{\mathbb F_q^K\times\mathbb F_q^K}$ with $\bar{\mathcal O}_X(1)=|+^K\rangle\langle+^K|$ and $\bar{\mathcal O}_Z(1)=|0^K\rangle\langle0^K|$.
--   * **Classical function gate on the logical qudits** (Definition 3.13, used in Lemma 5.18): for $f:\mathbb F_q^K\to\mathbb F_q^K$ and $\zeta\in\mathbb C^{\mathbb F_q^K}$, $CF^\zeta_{Z,f}(\rho)=\sum_x\zeta_x\langle x|\rho|x\rangle|f(x)\rangle\langle f(x)|$ and $CF^\zeta_{X,f}=H^{\otimes K}CF^\zeta_{Z,f}((H^\dagger)^{\otimes K}\cdot H^{\otimes K})(H^\dagger)^{\otimes K}$.
--   * **Disjoint union of encoded codes** (Definition 3.26): $(C,\mathrm{Enc})=\bigsqcup_b(C_b,\mathrm{Enc}_b)$ with $(\bigsqcup_bC_b)_\alpha=\bigoplus_b(C_b)_\alpha$ and $\mathrm{Enc}=\bigoplus_b\mathrm{Enc}_b$, on $N=\bigsqcup_bN_b$, $K=\bigsqcup_bK_b$, $K'=\bigsqcup_bK'_b$.
--
--   **Formalization Note** A superoperator $\mathbb C\to\mathbb C^{\mathbb F_q^K\times\mathbb F_q^K}$ is a superoperator from the empty set of qudits (whose operator space is one-dimensional). $CF$ on $K$ has $m_1=m_2=|K|$, so no zero padding occurs. The disjoint union reuses `unionCode` and keeps only its code and encoding map; Lemma 5.18 chooses the gauge operators and bad sets of the union itself.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.4, p. 46; Lemma 5.18, pp. 61-62; Definition 3.13, p. 24; Definition 3.26, p. 28

import Mathlib
import Definitions.hex_e6.hex_8b.Def_AdvFTQC_ErrorCorrection_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-!
# Logical superoperators of the gadgets of Sections 5.2 and 5.8

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Lemma 5.4 (state preparation `Ō_X(1) = |+^K⟩⟨+^K|`,
`Ō_Z(1) = |0^K⟩⟨0^K|`, p. 46) and Lemma 5.18 (`CF^ζ̄_{α,f}` on the logical qudits `K`, p. 62),
with Definition 3.13 (p. 24).

**Formalization Note.**
* `α = true` is the basis `X`, `α = false` is `Z`. `initState (fun _ => true)` is
  `|+^K⟩⟨+^K|` and `initState (fun _ => false)` is `|0^K⟩⟨0^K|` (mission I's `initState`).
* A superoperator `C → C^{F^K × F^K}` is a superoperator from the empty set of qudits
  (`Op F Empty` is one-dimensional).
* `unionEnc` is the disjoint union `(C, Enc) = ⊔_b (C_b, Enc_b)` of encoded codes (Definition 3.26,
  p. 28, without the gauge operators and bad sets, which Lemma 5.18 chooses for the union itself).
* `CF^ζ_{α,f}` for `f : F^K → F^K` acts on the logical qudits `K` (an arbitrary finite type, here
  `m₁ = m₂ = |K|`): Definition 3.13's formula with `x|_{[m₁]} = x` and no zero padding.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The state preparation `Ō_α : C → C^{F^K × F^K}`, `Ō_X(1) = |+^K⟩⟨+^K|`,
`Ō_Z(1) = |0^K⟩⟨0^K|` (Lemma 5.4, Item 1). -/
noncomputable def prepSup (K : Type) [Fintype K] (α : Bool) : AdvFTQC.Gadgets.SupOp F Empty K :=
  AdvFTQC.Gadgets.ofLiouville fun yy _ => AdvFTQC.Gadgets.initState (F := F) (fun _ : K => α) yy.1 yy.2

/-- The `ζ`-postselected classical function gate `CF^ζ_{Z,f}(ρ) = Σ_x ζ_x ⟨x|ρ|x⟩ |f(x)⟩⟨f(x)|`
for `f : F^K → F^K` on the qudits `K` (Definition 3.13, p. 24). -/
noncomputable def cfZOn {K : Type} [Fintype K] [DecidableEq K] (f : (K → F) → (K → F))
    (ζ : (K → F) → ℂ) : AdvFTQC.Gadgets.SupOp F K K :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx => if xx.1 = xx.2 ∧ yy.1 = f xx.1 ∧ yy.2 = f xx.1 then ζ xx.1 else 0

/-- The `ζ`-postselected classical function gate
`CF^ζ_{X,f}(ρ) = H^{⊗K} CF^ζ_{Z,f}((H†)^{⊗K} ρ H^{⊗K}) (H†)^{⊗K}` (Definition 3.13, p. 24). -/
noncomputable def cfXOn {K : Type} [Fintype K] [DecidableEq K] (f : (K → F) → (K → F))
    (ζ : (K → F) → ℂ) : AdvFTQC.Gadgets.SupOp F K K :=
  AdvFTQC.Gadgets.sandwich AdvFTQC.Gadgets.hadamardPow (AdvFTQC.Gadgets.hadamardPow)ᴴ ∘ₗ cfZOn f ζ ∘ₗ AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.hadamardPow)ᴴ AdvFTQC.Gadgets.hadamardPow

/-- `CF^ζ_{α,f}` on the qudits `K`: `cfXOn` for `α = X` (`true`), `cfZOn` for `α = Z`. -/
noncomputable def cfOn {K : Type} [Fintype K] [DecidableEq K] (α : Bool) (f : (K → F) → (K → F))
    (ζ : (K → F) → ℂ) : AdvFTQC.Gadgets.SupOp F K K :=
  if α then cfXOn f ζ else cfZOn f ζ

/-- The **disjoint union** `(C, Enc) = ⊔_b (C_b, Enc_b)` of encoded CSS subsystem codes
(Definition 3.26, p. 28): `(⊔_b C_b)_α = ⊕_b (C_b)_α` and `Enc = ⊕_b Enc_b`, on the qudits
`Σ b, V_b`, logical register `Σ b, K_b` and gauge register `Σ b, K'_b` (the code and encoding map of
`unionCode`; its gauge operators and bad sets are not used). -/
def unionEnc {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ K'ᵢ : ι → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)]
    [∀ i, DecidableEq (Kᵢ i)] [∀ i, Fintype (K'ᵢ i)] [∀ i, DecidableEq (K'ᵢ i)]
    (D : ∀ i, EncodedCode F (W i) (Kᵢ i) (K'ᵢ i)) :
    EncodedCode F (Σ i, W i) (Σ i, Kᵢ i) (Σ i, K'ᵢ i) :=
  (unionCode fun i => (⟨D i, Set.univ, ∅⟩ : DecoratedCode F (W i) (Kᵢ i) (K'ᵢ i))).toEncodedCode

end AdvFTQC.ErrorCorrection


