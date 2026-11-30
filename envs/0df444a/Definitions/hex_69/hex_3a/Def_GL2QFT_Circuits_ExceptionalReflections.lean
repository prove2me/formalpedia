-- Prove2me | Definitions.hex_69.hex_3a.Def_GL2QFT_Circuits_ExceptionalReflections
-- name    : GL2QFT_Circuits_ExceptionalReflections
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T02:47:22.792239+00:00
-- url     : https://prove2.me/theorems/693af94e-8412-5d94-8ae1-359abca31945
-- title:
--   Exceptional root slots and reflection normals for the GL(2,q) transform
-- statement:
--   For $2\alpha=\gamma$ in the cyclic exponent labels, the carry in doubling the representative of $\alpha$ determines its slot. Each slot contains at most one root for each $\gamma$. Write $a_\alpha=A_\gamma|c_\alpha\rangle$, $d_\alpha=|\det_\alpha\rangle$ and $s_\alpha=\chi_\alpha(-1)/\sqrt q$. The vector
--   $$n_\alpha=-\sqrt{(1+s_\alpha)/2}\,a_\alpha+\sqrt{(1-s_\alpha)/2}\,d_\alpha$$
--   is the normal used in the exceptional correction. The slot gate acts blockwise in $\gamma$ as the identity minus twice the sum of the corresponding rank-one projectors. An empty slot acts by the identity.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional correction and exceptional target-column preparation (v1 Lemmas 6.31–6.32 and Figure 10). The Gram argument uses the verified Prove2Me formalization GL2QFT.Supplement.theorem_6_27.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

/-! Exceptional root slots and Householder normals for the correction gate in
Bruinsma et al., §6.5, proof of the exceptional correction lemma. -/
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement.AGammaGates
namespace GL2QFT.Circuits.Exceptional

abbrev Out (D : FieldData) := D.Irr ⊕ D.Irr
abbrev Reg (D : FieldData) := D.Lab × Out D

/-- The carry in doubling an exponent partitions the roots into two singleton slots. -/
def slot (D : FieldData) (α : D.Lab) : Bool := decide (D.q-1 ≤ 2*α.val)

def roots (D : FieldData) (γ : D.Lab) (b : Bool) : Finset D.Lab :=
  Finset.univ.filter fun α : D.Lab => 2*α=γ ∧ slot D α=b

def target (D : FieldData) (γ α : D.Lab) : Out D → ℂ := fun o => AGammaExt D γ D.Irr o (some α)
def det (D : FieldData) (α : D.Lab) : Out D → ℂ := eO D (.inl (.inl α))

def signed (D : FieldData) (α : D.Lab) : ℝ := (D.chi α (-1)).re / Real.sqrt D.q
def plus (D : FieldData) (α : D.Lab) : ℝ := Real.sqrt ((1+signed D α)/2)
def minus (D : FieldData) (α : D.Lab) : ℝ := Real.sqrt ((1-signed D α)/2)

def normal (D : FieldData) (γ α : D.Lab) : Out D → ℂ :=
  (-(plus D α : ℂ)) • target D γ α + (minus D α : ℂ) • det D α

def outer {ι : Type} (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)

def projector (D : FieldData) (γ : D.Lab) (b : Bool) : Matrix (Out D) (Out D) ℂ :=
  ∑ α ∈ roots D γ b, outer (normal D γ α)

def reflect (D : FieldData) (γ : D.Lab) (b : Bool) : Matrix (Out D) (Out D) ℂ :=
  1 - (2 : ℂ) • projector D γ b

def gate (D : FieldData) (b : Bool) : Matrix (Reg D) (Reg D) ℂ := subMat (fun γ => reflect D γ b)

end GL2QFT.Circuits.Exceptional


