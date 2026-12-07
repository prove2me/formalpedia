-- Prove2me | Definitions.hex_0d.hex_7b.Def_GaloisQudits_Review_Gates
-- name    : GaloisQudits_Review_Gates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:46.427977+00:00
-- url     : https://prove2.me/theorems/0d7b907c-adf1-500f-84f2-47b955bd54e8
-- title:
--   Galois-qudit gates CNOT, $H$, $M^\delta$, $CCZ^\gamma$, $C^{(l-1)}Z^\gamma$, $U^\beta_m$
-- statement:
--   Gates on Galois qudits, acting on computational basis states:
--
--   1. $\mathrm{CNOT}\,|\eta_1\rangle|\eta_2\rangle=|\eta_1\rangle|\eta_2+\eta_1\rangle$ (two qudits);
--   2. $H|\eta\rangle=q^{-1/2}\sum_{\mu\in\mathbb F_q}(-1)^{\operatorname{tr}(\mu\eta)}|\mu\rangle$;
--   3. $M^\delta|\eta\rangle=|\delta\eta\rangle$ for $\delta\in\mathbb F_q$. Applied to qudit $i$ of a register, it multiplies the $i$-th label by $\delta$;
--   4. $CCZ^\gamma|\eta_1\eta_2\eta_3\rangle=(-1)^{\operatorname{tr}(\gamma\eta_1\eta_2\eta_3)}|\eta_1\eta_2\eta_3\rangle$;
--   5. $C^{(l-1)}Z^\gamma|\eta_1\cdots\eta_l\rangle=(-1)^{\operatorname{tr}(\gamma\eta_1\cdots\eta_l)}|\eta_1\cdots\eta_l\rangle$ on $l$ qudits;
--   6. $U^\beta_m|\eta\rangle=(-1)^{\operatorname{tr}(\beta\eta^m)}|\eta\rangle$ for $m\ge1$.
--
--   These gates are the paper's examples of Clifford and non-Clifford Galois-qudit gates.
--
--   **Formalization Note** Each gate is a complex matrix indexed by $\mathbb F_q^l$ for $l$ qudits; one-qudit gates use $l=1$. The paper names $C^{(l-1)}Z^\gamma$ without displaying its action. The phase above is the evident generalisation of Eq. (23).
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 2.2, Eqs. (20)-(25), p. 6

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

namespace GaloisQudits.Review

/-! Galois-qudit gates (Wills, arXiv:2605.18981v1, Sec. 2.2, Eqs. (20)-(25), p. 6). A gate on
`l` qudits is a complex matrix indexed by `Fin l → F_q` (computational basis `|η₁⋯η_l⟩`);
one-qudit gates use `Fin 1 → F_q`. -/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

/-- The qudit **CNOT** on two qudits: `CNOT |η₁⟩|η₂⟩ = |η₁⟩|η₂ + η₁⟩` (Eq. (20)). -/
def cnot : Matrix (Fin 2 → F) (Fin 2 → F) ℂ :=
  fun w' w => if w' = ![w 0, w 1 + w 0] then 1 else 0

/-- The qudit **Hadamard**: `H |η⟩ = q^{-1/2} ∑_{μ ∈ F_q} (-1)^{tr(μη)} |μ⟩` (Eq. (21)). -/
noncomputable def hadamard : Matrix (Fin 1 → F) (Fin 1 → F) ℂ :=
  fun μ η => ((Real.sqrt (Fintype.card F) : ℂ))⁻¹ * chi F (μ 0 * η 0)

/-- The **multiplication gate** `M^δ` acting on qudit `i` of a register indexed by `ι`:
`|w⟩ ↦ |w'⟩` with `w'ᵢ = δ wᵢ` and `w'ⱼ = wⱼ` for `j ≠ i` (Eq. (22); Eq. (24) uses it on the
first of three qudits). The one-qudit gate `M^δ` is `mulGateAt (0 : Fin 1) δ`. -/
def mulGateAt {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (δ : F) : Matrix (ι → F) (ι → F) ℂ :=
  fun w' w => if w' = Function.update w i (δ * w i) then 1 else 0

/-- The multi-controlled gate `C^{(l-1)}Z^γ` on `l` qudits:
`|η₁⋯η_l⟩ ↦ (-1)^{tr(γ η₁ ⋯ η_l)} |η₁⋯η_l⟩` (p. 6, the evident generalisation of Eq. (23)). -/
noncomputable def ctrlZ (l : ℕ) (γ : F) : Matrix (Fin l → F) (Fin l → F) ℂ :=
  Matrix.diagonal fun w => chi F (γ * ∏ i, w i)

/-- The three-qudit gate `CCZ^γ |η₁η₂η₃⟩ = (-1)^{tr(γη₁η₂η₃)} |η₁η₂η₃⟩` (Eq. (23)). -/
noncomputable def ccz (γ : F) : Matrix (Fin 3 → F) (Fin 3 → F) ℂ :=
  Matrix.diagonal fun w => chi F (γ * w 0 * w 1 * w 2)

/-- The one-qudit gate `U^β_m |η⟩ = (-1)^{tr(β η^m)} |η⟩` (Eq. (25)). -/
noncomputable def uGate (β : F) (m : ℕ) : Matrix (Fin 1 → F) (Fin 1 → F) ℂ :=
  Matrix.diagonal fun w => chi F (β * w 0 ^ m)

end GaloisQudits.Review


