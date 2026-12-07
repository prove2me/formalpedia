-- Prove2me | Definitions.hex_7c.hex_36.Def_ConstTimeSurgeryHGP_Toric
-- name    : ConstTimeSurgeryHGP_Toric
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:14.871483+00:00
-- url     : https://prove2.me/theorems/7c367228-1dbd-51b4-a7e0-5779bb9171da
-- title:
--   Toric-code surgery setting of Appendix B
-- statement:
--   For $d\ge0$ the **cyclic repetition complex** of length $d$ is the two-term complex $\mathbb F_2^d\to\mathbb F_2^d$ whose parity-check matrix sends the $j$-th bit to $e_j+e_{j+1}$ (indices mod $d$). The toric code of distance $d$ is the hypergraph product of two such complexes, so $n_C=n_D=m_C=m_D=d$.
--
--   For $M$ toric codes the first factor is replaced by
--
--   $$
--   C'_\bullet=C'_1\xrightarrow{\partial'_C}C'_0,\qquad C'_i=\bigoplus_{j\in[M]}C^{(j)}_i\cong\mathbb F_2^M\otimes\mathbb F_2^d,\qquad \partial'_C=I_M\otimes\partial_C .
--   $$
--
--   For $b_1,\dots,b_t\in\mathbb F_2^M$ the **orthogonal subspace** is $B^{\perp}=\{x\in\mathbb F_2^M:x^{\top}b_i=0\ \forall i\in[t]\}$ (B12). A **toric surgery gadget** measuring $\bar Z^{\mathrm v}_b=((b\otimes\mathbf 1_d)\otimes e_l,0)$ is a three-term complex $G_\bullet$ with a chain map $g:G_\bullet\to C'_\bullet$ satisfying gadget conditions 2, 3 (for $L=b\otimes\mathbf 1_d$) and 4; condition 1 is relaxed. **Condition (B15)** relative to a subspace $B^\perp$ requires
--
--   $$
--   g_1^{\top}(b^{\perp}\otimes e_g)=0\quad\text{for every }b^{\perp}\in B^{\perp}\text{ and every unit vector }e_g\in\mathbb F_2^{n_C}.
--   $$
--
--   These are the standing assumptions of Propositions 8-10.
--
--   **Formalization Note** The paper writes $g[i]_1^{-1}$ in (B15); its use in (B19) and (B25) is the transpose of $g[i]_1$, which is what `CondB15` states. Since $g_1^\top$ vanishes on $B^\perp\otimes\mathbb F_2^{d}$ exactly when every bit $(m,k)$ in the image of $g_1$ has $e_m\in\operatorname{span}B$, (B15) relative to $\{b\}^\perp$ for a single $b$ together with $g_1(\mathbf 1)=b\otimes\mathbf 1_d$ forces $b$ to be $0$ or a unit vector. `bitVec`, `checkVec` place vectors of $\mathbb F_2^M\otimes\mathbb F_2^d$ in degree 1 or 0 of $C'_\bullet$; `repBitVec`, `repCheckVec` do the same for the repetition complex $D_\bullet$.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Appendix B, eqs. (B1)-(B8), (B12), (B14)-(B15), pp. 25-27

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

/-!
The toric-code setting of Appendix B (arXiv:2603.02157v1, eqs. (B1)-(B8), (B12), (B15),
pp. 25-27): cyclic repetition complexes, `M` copies `C′• = ⊕_{j ∈ [M]} C^{(j)}•` with
`∂′_C = I_M ⊗ ∂_C`, orthogonal complements in `𝔽₂^M`, and condition (B15).
-/

open scoped Kronecker

namespace ConstTimeSurgeryHGP

/-- The parity-check matrix of the cyclic repetition code of length `d`: bit `j` is checked
by checks `j` and `j + 1 (mod d)`, i.e. column `j` is `e_j + e_{j+1}`. -/
def cycMat (d : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun k j => (if k = j then 1 else 0) + (if k = finRotate d j then 1 else 0)

/-- The cyclic repetition complex `C_1 → C_0` of length `d` (`n = m = d`); a toric code of
distance `d` is the hypergraph product of two of them (eq. (B1)). -/
def cycComplex (d : ℕ) : BasedComplex :=
  classicalComplex (cycMat d)

/-- `M` copies of the cyclic repetition complex, `C′• = C′_1 → C′_0` with
`C′_i = ⊕_{j ∈ [M]} C^{(j)}_i ≅ 𝔽₂^M ⊗ C_i` and `∂′_C = I_M ⊗ ∂_C` (eq. (B5)); bits and
checks are indexed by pairs `(m, k) ∈ [M] × [d]`. -/
def toricCopies (M d : ℕ) : BasedComplex :=
  classicalComplex ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)

/-- A vector of `C′_1 = 𝔽₂^{M} ⊗ 𝔽₂^{d}`, placed in degree 1 of `C′•`. -/
def bitVec {M d : ℕ} (u : Fin M × Fin d → ZMod 2) : (toricCopies M d).Cell → ZMod 2 :=
  Sum.elim u 0

/-- A vector of `C′_0 = 𝔽₂^{M} ⊗ 𝔽₂^{d}`, placed in degree 0 of `C′•`. -/
def checkVec {M d : ℕ} (u : Fin M × Fin d → ZMod 2) : (toricCopies M d).Cell → ZMod 2 :=
  Sum.elim 0 u

/-- A vector of `D_1 = 𝔽₂^{d}` (bits of the cyclic repetition complex), placed in degree 1. -/
def repBitVec {d : ℕ} (u : Fin d → ZMod 2) : (cycComplex d).Cell → ZMod 2 :=
  Sum.elim u 0

/-- A vector of `D_0 = 𝔽₂^{d}` (checks of the cyclic repetition complex), placed in degree 0. -/
def repCheckVec {d : ℕ} (u : Fin d → ZMod 2) : (cycComplex d).Cell → ZMod 2 :=
  Sum.elim 0 u

/-- The orthogonal subspace (B12): `B^⊥ = {x ∈ 𝔽₂^M : xᵀ b_i = 0 for all i ∈ [t]}`. -/
def orthSubspace {t M : ℕ} (b : Fin t → Fin M → ZMod 2) : Set (Fin M → ZMod 2) :=
  {x | ∀ i, x ⬝ᵥ b i = 0}

/-- Condition (B15) relative to a subspace `Bperp ⊆ 𝔽₂^M`, with `g[i]_1^{-1}` read as the
transpose `g[i]_1ᵀ`: `g[i]_1ᵀ (b^⊥ ⊗ e_g) = 0` for every `b^⊥ ∈ Bperp` and every unit vector
`e_g ∈ 𝔽₂^{n_C}`. -/
def CondB15 {G : BasedComplex} {M d : ℕ} (g : ChainMap G (toricCopies M d))
    (Bperp : Set (Fin M → ZMod 2)) : Prop :=
  ∀ x ∈ Bperp, ∀ k : Fin d,
    g.mat.transpose.mulVec (bitVec fun p => x p.1 * (Pi.single k 1 : Fin d → ZMod 2) p.2) = 0

/-- A toric surgery gadget of Appendix B measuring `Z̄^v_b = ((b ⊗ c) ⊗ e_l, 0)`: a three-term
complex `G•` with a chain map `g : G• → C′•` satisfying gadget conditions 2, 3 (for
`L = b ⊗ 1_d`) and 4 (sparsity `w`); condition 1 (Cheeger constant) is not required. -/
def IsToricGadget {G : BasedComplex} {M d : ℕ} (g : ChainMap G (toricCopies M d))
    (b : Fin M → ZMod 2) (w : ℕ) : Prop :=
  IsThreeTerm G ∧ GadgetCond2 G ∧ GadgetCond3 g (bitVec fun p => b p.1) ∧ GadgetCond4 g w

end ConstTimeSurgeryHGP


