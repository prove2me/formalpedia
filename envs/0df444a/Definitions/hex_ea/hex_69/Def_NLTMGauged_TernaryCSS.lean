-- Prove2me | Definitions.hex_ea.hex_69.Def_NLTMGauged_TernaryCSS
-- name    : NLTMGauged_TernaryCSS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:42.918294+00:00
-- url     : https://prove2.me/theorems/ea699be0-c30e-5c73-a6da-1616a7917e77
-- title:
--   Ternary CSS codes: X(a), Z(b), check lists from H_X, H_Z, k, Hamming weight and distance (Eqs. (140)-(144))
-- statement:
--   Check matrices $H_X\in\mathbb F_3^{m_X\times n}$, $H_Z\in\mathbb F_3^{m_Z\times n}$ with $H_XH_Z^T=0$, $S_X=\mathrm{row}\,H_X$, $S_Z=\mathrm{row}\,H_Z$, and $k=n-\dim S_X-\dim S_Z$ (Eq. (140)). $X(a)=\bigotimes_vX^{a_v}$, $Z(b)=\bigotimes_vZ^{b_v}$ on $n$ qutrits (Eq. (141)); the check list is $X(\text{row}_i H_X)$ followed by $Z(\text{row}_j H_Z)$ ($m=m_X+m_Z$ checks). Hamming weight $|y|$ and $\mathrm{dist}(y,A)=\min_{z\in A}|y-z|$ (Eq. (144)).
--
--   **Formalization Note** Global phases are omitted as in the paper; the minimum in $\mathrm{dist}$ exists because $A$ is a nonempty subspace.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Appendix C.2, Eqs. (140)-(144), p. 27

import Mathlib
import Definitions.hex_de.hex_ec.Def_NLTMGauged_EnergyBarrier

/-!
# Ternary CSS codes (Eqs. (140)-(144))

arXiv:2609.40220v1, Appendix C.2, p. 27 (PDF 29).

Check matrices `H_X ∈ F₃^{m_X×n}`, `H_Z ∈ F₃^{m_Z×n}` with `H_X H_Zᵀ = 0`, `S_X = row H_X`,
`S_Z = row H_Z`, `k = n − dim S_X − dim S_Z`. `X(a) = ⊗_v X^{a_v}`, `Z(b) = ⊗_v Z^{b_v}` on `n`
qutrits; the check list is `X(row)` for the rows of `H_X` followed by `Z(row)` for the rows of
`H_Z` (`m = m_X + m_Z` checks). Hamming weights `|y|` and `dist(y, A) = min_{z ∈ A} |y − z|`.
-/

open Matrix

namespace NLTMGauged

/-- `X(a) = ⊗_v X^{a_v}` on `n` qutrits. -/
noncomputable def xPauli {n : ℕ} (a : Fin n → ZMod 3) : QtOp n :=
  weyl (fun _ : Fin n => 3) (fun v => ((a v).val : ℤ)) 0

/-- `Z(b) = ⊗_v Z^{b_v}` on `n` qutrits. -/
noncomputable def zPauli {n : ℕ} (b : Fin n → ZMod 3) : QtOp n :=
  weyl (fun _ : Fin n => 3) 0 (fun v => ((b v).val : ℤ))

/-- The CSS check list: `X(H_X row i)` then `Z(H_Z row j)`. -/
noncomputable def cssChecks {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 3))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3)) : Fin mX ⊕ Fin mZ → QtOp n :=
  Sum.elim (fun i => xPauli (HX i)) (fun j => zPauli (HZ j))

/-- `S_X = row H_X ⊆ F₃^n`. -/
def rowSpace {n m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 3)) : Submodule (ZMod 3) (Fin n → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range H)

/-- The CSS conditions of Eq. (140) with `k = n − dim S_X − dim S_Z`. -/
def IsTernaryCSS {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 3))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3)) (k : ℕ) : Prop :=
  HX * HZᵀ = 0 ∧
    (k : ℤ) = n - Module.finrank (ZMod 3) (rowSpace HX) - Module.finrank (ZMod 3) (rowSpace HZ)

open scoped Classical in
/-- Hamming weight of a ternary vector. -/
noncomputable def hwt {ι : Type} [Fintype ι] (y : ι → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => y i ≠ 0).card

/-- `dist(y, A) = min_{z ∈ A} |y − z|` for a subspace `A` (nonempty, so the minimum exists). -/
noncomputable def hdist {n : ℕ} (y : Fin n → ZMod 3) (A : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    ℕ :=
  sInf {w | ∃ z ∈ A, hwt (y - z) = w}

end NLTMGauged


