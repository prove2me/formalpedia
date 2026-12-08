-- Prove2me | Definitions.hex_46.hex_d8.Def_QMarkovRobust_Blocks
-- name    : QMarkovRobust_Blocks
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:30.739975+00:00
-- url     : https://prove2.me/theorems/46d8f553-c620-50ae-accb-15daaa4c7be4
-- title:
--   Block decompositions of $\hat B$, $q_j$, $\omega^{(j)}$, $\sigma^{(j)}$, $\chi^{(j)}$, $\omega[\delta]$, $\omega[\delta,\tau]$ and block Markov states (Eqs. (24), (26), (27), (30))
-- statement:
--   A direct sum decomposition $\hat B=\bigoplus_{j<k}B_j$ is the index set $\Sigma_j\beta_j$; the projection $P_j$ keeps block $j$. For an operator $\hat\rho$ on $A\hat BC$:
--
--   - **block part** $(1_{AC}\otimes P_j)\hat\rho(1_{AC}\otimes P_j)$, viewed on $AB_jC$;
--   - **block weight** $q_j=\operatorname{Tr}(1_{AC}\otimes P_j)\hat\rho$;
--   - **block state** $\omega^{(j)}=(1\otimes P_j)\hat\rho(1\otimes P_j)/q_j$ (the zero operator when $q_j=0$);
--   - **pinching** $\omega[\delta]=\bigoplus_j(1_{AC}\otimes P_j)\hat\rho(1_{AC}\otimes P_j)$ (Eq. (26)), on $A\hat BC$.
--
--   When $\hat B=\bigoplus_{j<k}b^L_j\otimes b^R_j$ with $\dim b^L_j=l_j$, $\dim b^R_j=r_j$:
--
--   - $\sigma^{(j)}=\operatorname{Tr}_{b^R_jC}\omega^{(j)}$ and $\chi^{(j)}=\operatorname{Tr}_{Ab^L_j}\omega^{(j)}$;
--   - **block Markov state** $\bigoplus_jp_j\,\mu^{(j)}_{Ab^L_j}\otimes\mu^{(j)}_{b^R_jC}$ (Eqs. (24), (30));
--   - **$\omega[\delta,\tau]$** $=\bigoplus_jq_j\,\sigma^{(j)}\otimes\chi^{(j)}$ (Eq. (27)).
--
--   **Formalization Note.** The ambient space is `BHat l r = Σ j : Fin k, Fin (l j) × Fin (r j)`. The direct sum $\delta$ and the tensor embeddings $\tau_j$ enter through one isometry $B\to\hat B$ (the paper notes the $\tau_j$ may be taken unitary, p. 5). The block state of a block with $q_j=0$ is the zero operator ($0^{-1}=0$). Every statement weights it by $q_j$ or omits the block, as the paper omits it.
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Section III-IV, pp. 5-7, Eqs. (23)-(27), (30)

import Mathlib
import Definitions.hex_8d.hex_b6.Def_QMarkovRobust_Basic

/-!
# Block decompositions of B̂ and the states ω[δ], ω[δ,τ] (Proposition 1, Eqs. (26)-(30))

Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Section IV, pp. 5-7.

A direct sum decomposition `δ : B ↪ B̂ = ⊕_{j<k} B_j` is modelled by the index type
`Σ j : Fin k, β j` (`B_j = ℂ^{β j}`), so that the block projection `P_j` keeps the coordinates
with first component `j`. With tensor product decompositions `τ_j : B_j ↪ b^L_j ⊗ b^R_j`, the
ambient space is `B̂ = Σ j, Fin (l j) × Fin (r j)`, and `δ`, `τ` enter through one isometry
`W : B → B̂` (PDF p. 5: the `τ_j` may be taken unitary).
-/

noncomputable section

open scoped Matrix ComplexOrder Kronecker

namespace QMarkovRobust

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
variable {k : ℕ}

/-- Block-diagonal assembly `⊕_j F_j` on `A × (Σ j, β j) × C` of operators `F_j` on
`A × β j × C`: the entry between `(a, ⟨j, x⟩, c)` and `(a', ⟨j', x'⟩, c')` is `F_j` at
`(a, x, c), (a', x', c')` when `j = j'`, and `0` otherwise. -/
def blockSum {β : Fin k → Type} (F : (j : Fin k) → Matrix (A × β j × C) (A × β j × C) ℂ) :
    Matrix (A × (Σ j, β j) × C) (A × (Σ j, β j) × C) ℂ :=
  fun u v =>
    if h : v.2.1.1 = u.2.1.1 then F u.2.1.1 (u.1, u.2.1.2, u.2.2) (v.1, h ▸ v.2.1.2, v.2.2)
    else 0

/-- The compression `(1_AC ⊗ P_j) ρ̂ (1_AC ⊗ P_j)` of an operator on `A × B̂ × C` to the `j`-th
block, as an operator on `A × B_j × C` (not normalized). -/
def blockPart {β : Fin k → Type} (ρh : Matrix (A × (Σ j, β j) × C) (A × (Σ j, β j) × C) ℂ)
    (j : Fin k) : Matrix (A × β j × C) (A × β j × C) ℂ :=
  fun u v => ρh (u.1, ⟨j, u.2.1⟩, u.2.2) (v.1, ⟨j, v.2.1⟩, v.2.2)

/-- The block probability `q_j = Tr (1_AC ⊗ P_j) ρ̂` (Eq. (26)). -/
def blockWeight {β : Fin k → Type} [∀ j, Fintype (β j)]
    (ρh : Matrix (A × (Σ j, β j) × C) (A × (Σ j, β j) × C) ℂ) (j : Fin k) : ℝ :=
  (blockPart ρh j).trace.re

/-- The normalized block state `ω^(j) = (1_AC ⊗ P_j) ρ̂ (1_AC ⊗ P_j) / q_j` (Eq. (26)). When
`q_j = 0` this is the zero operator (`0⁻¹ = 0`); every formula of the mission weights it by
`q_j` or omits the block, as the paper does. -/
def blockState {β : Fin k → Type} [∀ j, Fintype (β j)]
    (ρh : Matrix (A × (Σ j, β j) × C) (A × (Σ j, β j) × C) ℂ) (j : Fin k) :
    Matrix (A × β j × C) (A × β j × C) ℂ :=
  ((blockWeight ρh j : ℂ)⁻¹) • blockPart ρh j

/-- `ω[δ] = ⊕_j (1_AC ⊗ P_j) ρ̂ (1_AC ⊗ P_j)` (Eq. (26)), the pinching of `ρ̂` onto the blocks, as
an operator on the same space `A × B̂ × C`. -/
def omegaDelta {β : Fin k → Type}
    (ρh : Matrix (A × (Σ j, β j) × C) (A × (Σ j, β j) × C) ℂ) :
    Matrix (A × (Σ j, β j) × C) (A × (Σ j, β j) × C) ℂ :=
  blockSum (fun j => blockPart ρh j)

section tensorBlocks

variable {L R : Type}

/-- Regrouping `A × (L × R) × C ≃ (A × L) × (R × C)`. -/
def regroup (A L R C : Type) : A × (L × R) × C ≃ (A × L) × (R × C) where
  toFun u := ((u.1, u.2.1.1), (u.2.1.2, u.2.2))
  invFun v := (v.1.1, (v.1.2, v.2.1), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- An operator on `A × (L × R) × C` viewed on `(A ⊗ L) ⊗ (R ⊗ C)`. -/
def asLR (M : Matrix (A × (L × R) × C) (A × (L × R) × C) ℂ) :
    Matrix ((A × L) × (R × C)) ((A × L) × (R × C)) ℂ :=
  M.submatrix (regroup A L R C).symm (regroup A L R C).symm

/-- The product `X_{A L} ⊗ Y_{R C}` as an operator on `A × (L × R) × C`. -/
def tensorLR (X : Matrix (A × L) (A × L) ℂ) (Y : Matrix (R × C) (R × C) ℂ) :
    Matrix (A × (L × R) × C) (A × (L × R) × C) ℂ :=
  (X ⊗ₖ Y).submatrix (regroup A L R C) (regroup A L R C)

end tensorBlocks

variable {l r : Fin k → ℕ}

/-- The ambient space `B̂ = ⊕_{j<k} b^L_j ⊗ b^R_j` with `dim b^L_j = l j`, `dim b^R_j = r j`. -/
abbrev BHat (l r : Fin k → ℕ) : Type := Σ j : Fin k, Fin (l j) × Fin (r j)

/-- **Block Markov state** (Eqs. (24), (30)): `µ = ⊕_j p_j µ^(j)_{A b^L_j} ⊗ µ^(j)_{b^R_j C}` on
`A × B̂ × C`. -/
def blockMarkov (p : Fin k → ℝ) (μL : (j : Fin k) → Matrix (A × Fin (l j)) (A × Fin (l j)) ℂ)
    (μR : (j : Fin k) → Matrix (Fin (r j) × C) (Fin (r j) × C) ℂ) :
    Matrix (A × BHat l r × C) (A × BHat l r × C) ℂ :=
  blockSum (fun j => ((p j : ℂ)) • tensorLR (μL j) (μR j))

/-- `σ^(j)_{A b^L_j} = Tr_{b^R_j C} ω^(j)` (Proposition 1). -/
def sigmaBlk (ρh : Matrix (A × BHat l r × C) (A × BHat l r × C) ℂ) (j : Fin k) :
    Matrix (A × Fin (l j)) (A × Fin (l j)) ℂ :=
  WildeQIT.partialTraceRight (asLR (blockState ρh j))

/-- `χ^(j)_{b^R_j C} = Tr_{A b^L_j} ω^(j)` (Proposition 1). -/
def chiBlk (ρh : Matrix (A × BHat l r × C) (A × BHat l r × C) ℂ) (j : Fin k) :
    Matrix (Fin (r j) × C) (Fin (r j) × C) ℂ :=
  WildeQIT.partialTraceLeft (asLR (blockState ρh j))

/-- **ω[δ,τ], Eq. (27)**: `⊕_j q_j σ^(j)_{A b^L_j} ⊗ χ^(j)_{b^R_j C}`. Blocks with `q_j = 0`
contribute the zero operator. -/
def omegaDT (ρh : Matrix (A × BHat l r × C) (A × BHat l r × C) ℂ) :
    Matrix (A × BHat l r × C) (A × BHat l r × C) ℂ :=
  blockMarkov (blockWeight ρh) (sigmaBlk ρh) (chiBlk ρh)

end QMarkovRobust


