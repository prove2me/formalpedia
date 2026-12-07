-- Prove2me | Definitions.hex_67.hex_13.Def_LocalLindbladLearn_ChiMatrix
-- name    : LocalLindbladLearn_ChiMatrix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:17.16598+00:00
-- url     : https://prove2.me/theorems/6713f7c9-33ef-51b0-8693-925a1b4d8d7a
-- title:
--   Local extension sums and the local inverse Walsh–Hadamard transform
-- statement:
--   Every linear map $\Phi$ on $n$-qubit operators has a unique $\chi$-matrix expansion (Eq. (15), p. 27)
--   $$\Phi(A)=\sum_{b,c}\chi_{bc}P_bAP_c ,$$
--   whose entries are the published `ArbLindbladLearn.chiCoeff`. This module defines:
--
--   1. the local extension sum (p. 29) of a family $\chi$, for a qubit set $S$, a shift $u$ and a label $b$:
--   $$\chi^S_{b,b\oplus u}=\sum_{b':\,b'|_S=b}\chi_{b',b'\oplus u};$$
--   2. the right-hand side of Eq. (22) applied to a family $F$ of PTM generator values,
--   $$\frac{1}{\xi_{b,b\oplus u}\,4^{|S|}}\sum_{w\in\mathbb F_2^{2S}}\xi^{-1}_{w\oplus u,w}\,F_{w\oplus u,w}\,(-1)^{\langle b,w\rangle_s};$$
--   applied to the estimates $\hat L$ this is the quantity $\hat\chi^S_{b,b\oplus u}$ computed by Algorithms 2 and 3;
--   3. the local Hadamard matrix $H_S$ with entries $(H_S)_{wb}=(-1)^{\langle b,w\rangle_s}$, indexed by the labels supported in $S$.
--
--   These are the objects of the local inversion step (Eq. (22)) and of the de-aliasing algorithms.
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Section 3.4, Eqs. (15)–(22), pp. 27–29 (PDF 29–31)

import Mathlib
import Definitions.hex_c8.hex_cc.Def_LocalLindbladLearn_PauliLabels
import Definitions.hex_c9.hex_c0.Def_ArbLindbladLearn_chiCoeff

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

/-!
# Local extension sums and the local inverse Walsh–Hadamard transform

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, Section 3.4, Eqs. (15)–(22) (pp. 27–29, PDF 29–31).

The `χ`-matrix of Eq. (15), `Φ(A) = Σ_{b,c} χ_bc P_b A P_c` for every linear map `Φ` on `n`-qubit
operators, is the published `ArbLindbladLearn.chiCoeff Φ b c` (the projection coefficient of `Φ`
on the orthogonal basis `A ↦ P_b A P_c`).
-/

noncomputable section

namespace LocalLindbladLearn

open LindbladTolerant.Testing

/-- The local extension sum `χ^S_{b, b⊕u} = Σ_{b' : b'|_S = b} χ_{b', b'⊕u}` (p. 29, before
Eq. (22)) of a family `χ` of coefficients, for a qubit set `S`, a shift `u` and a label `b`
(the paper takes `b ∈ 𝔽₂^{2S}` and `u` supported on `S`). -/
def localExtSum {n : ℕ} (χ : Pauli n → Pauli n → ℂ) (S : Finset (Fin n)) (u b : Pauli n) : ℂ := by
  classical
  exact ∑ b' ∈ Finset.univ.filter (fun b' : Pauli n => restrict b' S = b), χ b' (pxor b' u)

/-- The right-hand side of Eq. (22) (p. 29) applied to a family `F` of PTM generator values
(`F v w` in the role of `L_vw`):
`(1 / (ξ_{b,b⊕u} 4^{|S|})) Σ_{w ∈ 𝔽₂^{2S}} ξ_{w⊕u,w}^{−1} F_{w⊕u,w} (−1)^{⟨b,w⟩_s}`.
Applied to the true `L` it is the local inverse Walsh–Hadamard transform; applied to estimates
`L̂` it is the estimate `χ̂^S_{b,b⊕u}` computed in Algorithms 2 and 3 (line 4, resp. line 9). -/
def eq22Inv {n : ℕ} (F : Pauli n → Pauli n → ℂ) (S : Finset (Fin n)) (u b : Pauli n) : ℂ :=
  (1 / (xi b (pxor b u) * (4 : ℂ) ^ S.card)) *
    ∑ w ∈ localLabels S, (xi (pxor w u) w)⁻¹ * F (pxor w u) w * (sgn (symp b w) : ℂ)

/-- The local Walsh–Hadamard matrix `H_S` with entries `(H_S)_{w b} = (−1)^{⟨b, w⟩_s}`, indexed
by the labels supported in `S` (p. 29, after Eq. (19)). -/
def hadamardS {n : ℕ} (S : Finset (Fin n)) :
    Matrix {a : Pauli n // support a ⊆ S} {a : Pauli n // support a ⊆ S} ℤ :=
  fun w b => sgn (symp b.1 w.1)

end LocalLindbladLearn


