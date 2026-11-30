-- Prove2me | Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
-- name    : LeeYangGap_SpectralGap_LYTools
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:56.62109+00:00
-- url     : https://prove2.me/theorems/479a536a-f593-53e5-bcb2-8fa6d89b6f7b
-- title:
--   Lee–Yang tensor tools and symmetrized Trotter step
-- statement:
--   Auxiliary objects for the zero-freeness and Trotter analysis of Lee–Yang Hamiltonians.
--
--   1. **Generating polynomial.** For an $n$-qubit operator $K$ (a complex matrix indexed by configurations $x\in\{0,1\}^n$),
--   $$G_K(z,w)=\sum_{x,x'}K_{xx'}\,z^x\,w^{x'},\qquad z^x=\prod_i z_i^{x_i}.$$
--   2. **Lee–Yang operator.** $K$ is Lee–Yang (radius one) if $G_K(z,w)\neq0$ whenever $|z_i|<1$ and $|w_i|<1$ for all $i$.
--   3. **Diagonal weight.** $D(y)=\prod_i\big(|0\rangle\langle0|_i+y_i|1\rangle\langle1|_i\big)$, the diagonal operator with entries $y^x$; it is the operator inserted in each Trotter layer in Eq. (3).
--   4. **Bond parity projector.** For a bond $ij$, $P_{ij}$ is the diagonal projector onto configurations with $x_i=x_j$.
--   5. **Symmetrized Trotter step.** With $F=\sum_iZ_i$ and $L$ the product of bond exponentials of Eq. (5),
--   $$R=e^{\epsilon hF/2}\,L^\dagger L\,e^{\epsilon hF/2},$$
--   the Hermitian positive operator to which the Trotter step $S_\epsilon=Le^{\epsilon hF}L^\dagger$ is similar (Eq. (82)).
--
--   These objects follow the Lee–Yang tensor framework of Wong–Bravyi–Gosset–Liu (arXiv:2602.03605, Section 2) and the Trotter notation of Rayudu–Takahashi.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Eqs. (3)-(5), (82); B. Wong, S. Bravyi, D. Gosset, Y. Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605, Section 2

import Mathlib
import Definitions.hex_fc.hex_60.Def_LeeYangGap_SpectralGap_Analytic
open scoped BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

/-- Generating polynomial of an `n`-qubit operator: `∑_{x,x'} K x x' z^x w^x'`. -/
def genPoly {n : ℕ} (K : QOp n) (z w : Fin n → ℂ) : ℂ :=
  ∑ x : Config n, ∑ x' : Config n,
    K x x' * (∏ i, z i ^ (x i).val) * ∏ i, w i ^ (x' i).val

/-- Lee–Yang property (radius one): the generating polynomial has no zero
in the open unit polydisc in all `2n` variables. -/
def IsLY {n : ℕ} (K : QOp n) : Prop :=
  ∀ z w : Fin n → ℂ, (∀ i, ‖z i‖ < 1) → (∀ i, ‖w i‖ < 1) → genPoly K z w ≠ 0

/-- Diagonal operator `∏_i (|0⟩⟨0|_i + y_i |1⟩⟨1|_i)`. -/
def diagWeight {n : ℕ} (y : Fin n → ℂ) : QOp n :=
  Matrix.diagonal (fun x => ∏ i, y i ^ (x i).val)

/-- Projector onto configurations whose two bond endpoints agree. -/
def bondParityProj {n : ℕ} (b : Bond n) : QOp n :=
  Matrix.diagonal (fun x => if x b.left = x b.right then 1 else 0)

/-- Symmetrized Trotter step `e^{εh F/2} L† L e^{εh F/2}`, similar to `trotterStep`. -/
def trotterSym {n : ℕ} (B : System n) (h ε : ℝ) : QOp n :=
  mexp ((ε * h / 2 : ℂ) • fieldSum n) * (layerL B ε)ᴴ * layerL B ε *
    mexp ((ε * h / 2 : ℂ) • fieldSum n)

end LeeYangGap.SpectralGap


