-- Prove2me | Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
-- name    : ChanTomoPT_Dilation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:50.283119+00:00
-- url     : https://prove2.me/theorems/a181b738-afbe-5bce-ac7b-899a555d3499
-- title:
--   Partial trace over the ancilla, $\mathrm{Contract}_r$, $\mathrm{Dilation}^r(\mathcal E)$ and its Haar law (Notations 2.2, 2.3)
-- statement:
--   $\operatorname{tr}_{anc}$ is the partial trace over $H_{anc}=\mathbb C^r$; $\mathrm{Contract}_r(V)=\rho\mapsto\operatorname{tr}_{anc}(V\rho V^\dagger)$; $\mathrm{Dilation}^r(\mathcal E)$ is the set of isometries $V:\mathbb C^{d_1}\to\mathbb C^{d_2}\otimes\mathbb C^r$ with $\mathrm{Contract}_r(V)=\mathcal E$. The Haar law on $\mathrm{Dilation}^r(\mathcal E)$ is that of $(U\otimes I_{d_2})V_0$ for a Haar-random $U\in\mathbb U_r$ and a fixed dilation $V_0$; `dilExp V0 f` is $\mathbb E_{W\sim\mathrm{Dilation}^r(\mathcal E)}[f(W)]$. Also $\operatorname{tr}_{anc}(|X\rangle\!\rangle\langle\!\langle Y|)$, $\operatorname{tr}_{anc}(|X\rangle\!\rangle(\langle\!\langle Y|-\langle\!\langle Y'|))$ and $|i\rangle\langle j|_{anc}\otimes I_B$.
--
--   **Formalization Note** The output of a dilation is indexed (output, ancilla). Statements using `dilExp` quantify over every dilation $V_0$, so they do not depend on its choice.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Eq. (3), Notations 2.2 and 2.3, p. 14

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_d8.hex_e9.Def_ChanTomoPT_QChan

open Matrix MeasureTheory

namespace ChanTomoPT

/-!
# Stinespring dilations, `Contract`, and the Haar distribution on `Dilation^r(E)`

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §2.1, Eq. (3), Notations 2.2–2.3, p. 14.

The output of a dilation is `H_B ⊗ H_anc ≅ ℂ^{d2} ⊗ ℂ^r`, indexed by `Fin d2 × Fin r` (output
first, ancilla second); the paper writes the ancilla first in `V = ∑ᵢ |i⟩_anc ⊗ Eᵢ`, which is the
same space with the factors swapped. Haar-random unitaries are drawn from the published normalized
Haar probability measure `QAdvFew.PoQOracle.Supplement.haarU` on `Matrix.unitaryGroup ι ℂ`.
-/

/-- The partial trace over the ancilla, `tr_anc : L(H_B ⊗ H_anc) → L(H_B)`. -/
def ptraceAnc {B R : Type} [Fintype R] : Matrix (B × R) (B × R) ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun M := Matrix.of fun b b' => ∑ c, M (b, c) (b', c)
  map_add' M N := by ext b b'; simp [Finset.sum_add_distrib]
  map_smul' z M := by ext b b'; simp [Finset.mul_sum]

/-- `Contract_r(V) = ρ ↦ tr_anc(V ρ V†)` for `V : H_A → H_B ⊗ H_anc` (Notation 2.2, p. 14). -/
noncomputable def contract {A B R : Type} [Fintype A] [Fintype R] (V : Matrix (B × R) A ℂ) :
    Superop A B :=
  ptraceAnc ∘ₗ isoChan V

/-- `Dilation^r(E)`: the isometries `V : ℂ^{d1} → ℂ^{d2} ⊗ ℂ^r` with `tr_anc(V · V†) = E`
(Eq. (3) and Notation 2.2, p. 14); the ancilla has dimension exactly `r`. -/
def Dilation (r : ℕ) {d1 d2 : ℕ} (E : Superop (Fin d1) (Fin d2)) :
    Set (Matrix (Fin d2 × Fin r) (Fin d1) ℂ) :=
  {V | IsIsometry V ∧ contract V = E}

/-- `(U ⊗ I_{d2}) V`: the unitary `U` acts on the ancilla factor of the output of `V`. -/
def ancRot {A B R : Type} [Fintype B] [Fintype R] [DecidableEq B]
    (U : Matrix R R ℂ) (V : Matrix (B × R) A ℂ) : Matrix (B × R) A ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) U * V

/-- The expectation `E_{W ∼ Dilation^r(E)}[f(W)]` under the Haar distribution on `Dilation^r(E)`
(p. 14): fix a dilation `V0` of `E` and average `f((U ⊗ I_{d2}) V0)` over a Haar-random `U ∈ U_r`.

**Formalization Note.** The page notes that the law does not depend on the choice of `V0`;
the statements that use it quantify over every dilation `V0 ∈ Dilation^r(E)`. The functions
averaged in the paper (outcome probabilities) are continuous, so on the compact unitary group the
Bochner integral is the paper's expectation. -/
noncomputable def dilExp {d1 d2 r : ℕ} (V0 : Matrix (Fin d2 × Fin r) (Fin d1) ℂ)
    (f : Matrix (Fin d2 × Fin r) (Fin d1) ℂ → ℝ) : ℝ :=
  ∫ U, f (ancRot (U : Matrix (Fin r) (Fin r) ℂ) V0) ∂QAdvFew.PoQOracle.Supplement.haarU (Fin r)

/-- `tr_{anc}(|X⟩⟩⟨⟨Y|)` for `X, Y : H_A → H_B ⊗ H_anc`, an operator on `H_B ⊗ H_A` (output
first). With `|X⟩⟩ = ∑_a X|a⟩ ⊗ |a⟩`, its entry at `((b, a), (b', a'))` is
`∑_c X_{(b,c), a} conj(Y_{(b',c), a'})`. In particular `trAncOuter V V = C_{tr_anc(V·V†)}`. -/
def trAncOuter {A B R : Type} [Fintype R] (X Y : Matrix (B × R) A ℂ) :
    Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun p q => ∑ c, X (p.1, c) p.2 * star (Y (q.1, c) q.2)

/-- `tr_anc(|X⟩⟩(⟨⟨Y| − ⟨⟨Y′|))`, the operator of Lemmas 5.5–5.18 and 7.3 (pp. 46–66). -/
def trAncDiff {A B R : Type} [Fintype R] (X Y Y' : Matrix (B × R) A ℂ) :
    Matrix (B × A) (B × A) ℂ :=
  trAncOuter X Y - trAncOuter X Y'

/-- `|i⟩⟨j|_anc ⊗ I_B` on `H_B ⊗ H_anc` (indexed `Fin d2 × Fin r`, `B` first; Lemma 7.4, p. 67). -/
def ancUnit (d2 r : ℕ) (i j : Fin r) : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = i ∧ q.2 = j then 1 else 0

end ChanTomoPT


