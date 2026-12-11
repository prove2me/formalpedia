-- Prove2me | Definitions.hex_fb.hex_6a.Def_QAlgorithms_OptimalQLSPPaper_SearchParity
-- name    : QAlgorithms_OptimalQLSPPaper_SearchParity
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-12-10T22:46:24.164272+00:00
-- url     : https://prove2.me/theorems/fb6a1b6e-8548-58d5-ae4f-4709cc4e4db4
-- title:
--   $\mathrm{LR}_D$, $F_{R,D}=\mathrm{XOR}_R\circ\mathrm{LR}_D$ and the circuit $C_y$ (§3.3–3.4)
-- statement:
--   The promise problem $\mathrm{LR}_D$ (weight-one strings; output whether the marked position is in the right half), its $R$-fold XOR composition $F_{R,D}$ with its promise domain, the shift $P$ read off the input string ($P_{rk}=y_{r-k\bmod D}$), the gate $B|j\rangle|a\rangle=|j\rangle|a\oplus\mathrm{msb}(j)\rangle$, and the $3R$ gates of $C_y=\prod_i(P_{\sigma_i}^\dagger\otimes I)B(P_{\sigma_i}\otimes I)$.
--
--   Source: Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
noncomputable section

open scoped Matrix

namespace QAlgorithms.OptimalQLSPPaper

/-- arXiv:2609.35660v1, §3.3: the promise domain of `LR_D`: strings `y ∈ {0,1}^D` of Hamming
weight exactly one. -/
def lrDomain (D : ℕ) : Finset (Fin D → Bool) :=
  Finset.univ.filter fun y => (Finset.univ.filter fun j => y j = true).card = 1

/-- arXiv:2609.35660v1, §3.3: `LR_D(y) = 0` if the marked position is in the left half
`{0, …, D/2 − 1}` and `1` if it is in the right half (meaningful on `lrDomain D`). -/
def lrValue {D : ℕ} (y : Fin D → Bool) : Bool :=
  decide (∃ j : Fin D, y j = true ∧ D / 2 ≤ j.val)

/-- arXiv:2609.35660v1, §3.3: the promise domain of `F_{R,D} = XOR_R ∘ LR_D` on inputs
`(y¹, …, y^R)`, indexed by `(i, j) : Fin R × Fin D`. -/
def frdDomain (R D : ℕ) : Finset (Fin R × Fin D → Bool) :=
  Finset.univ.filter fun y => ∀ i, (fun j => y (i, j)) ∈ lrDomain D

/-- arXiv:2609.35660v1, §3.3: `F_{R,D}(y¹, …, y^R) = ⊕_i LR_D(y^i)`. -/
def frdValue {R D : ℕ} (y : Fin R × Fin D → Bool) : Bool :=
  (List.finRange R).foldl (fun acc i => xor acc (lrValue fun j => y (i, j))) false

/-- arXiv:2609.35660v1, §3.4: the shift `P_σ`, read off the string: `(P)_{rk} = y_{r−k mod D}`
(for a weight-one `y` with marked position `σ` this is `|j⟩ ↦ |j+σ mod D⟩`). -/
def shiftFromString {D : ℕ} (y : Fin D → Bool) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun r k => if y (r - k) = true then 1 else 0

/-- arXiv:2609.35660v1, §3.4: `B|j⟩|a⟩ = |j⟩|a ⊕ msb(j)⟩`, `msb(j) = 1` iff `j ≥ D/2`. -/
def msbGate (D : ℕ) : Matrix (Fin D × Bool) (Fin D × Bool) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = xor q.2 (decide (D / 2 ≤ q.1.val)) then 1 else 0

/-- arXiv:2609.35660v1, §3.4: the `3R` gates of `C_y = ∏_i (P_{σ_i}† ⊗ I₂) B (P_{σ_i} ⊗ I₂)`,
gate `3i` being `P_{σ_i} ⊗ I₂`, gate `3i+1` being `B`, gate `3i+2` being `P_{σ_i}† ⊗ I₂`. -/
def frdGates {R D : ℕ} (y : Fin R × Fin D → Bool) (g : Fin (3 * R)) :
    Matrix (Fin D × Bool) (Fin D × Bool) ℂ :=
  let i : Fin R := ⟨g.val / 3, by omega⟩
  let P := shiftFromString fun j => y (i, j)
  if g.val % 3 = 0 then Matrix.kronecker P 1
  else if g.val % 3 = 1 then msbGate D
  else Matrix.kronecker Pᴴ 1

end QAlgorithms.OptimalQLSPPaper


