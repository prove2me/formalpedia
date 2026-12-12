-- Prove2me | Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
-- name    : SymBoolFunc_MinimalPolynomial
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:22:12.061728+00:00
-- url     : https://prove2.me/theorems/342117b5-f99e-51d5-a6c2-980e1f6db64e
-- title:
--   Minimal polynomial of a two-sided sequence, two-sided Hankel matrices, and the component $y_{\mathcal Z}$ on a root set
-- statement:
--   Notions of Section 3.3 (*Recurrences*).
--
--   - **`IsMinimalPolynomial y P`**: $P$ is the minimal polynomial of the two-sided sequence $y$. That is, $P$ is monic, $y$ satisfies $P$ ($P(\mathsf S)y=0$), and $P$ divides every polynomial that $y$ satisfies.
--   - **`twoSidedHankel y k d`**: the Hankel matrix $(y_{k+i+j})_{0\le i,j<d}$ at an integer position $k$ (Lemma 3.2).
--   - **`rootPart P Z`**: for $P\in\mathbb C[z]$ and a finite set $\mathcal Z\subset\mathbb C$, the factor $\prod_{a\in\mathcal Z}(z-a)^{m_a}$, where $m_a$ is the multiplicity of $a$ as a root of $P$ ($m_a=0$ if $a$ is not a root).
--   - **`rootCompl P Z`**: the complementary factor $\prod_{a}(z-a)^{m_a}$ over the roots $a$ of $P$ not in $\mathcal Z$. The theorem `isCoprime_rootPart_rootCompl` states that the two factors are coprime.
--   - **`seqComponent P Z y`**: the *component* $y_{\mathcal Z}$ of $y$ on the roots in $\mathcal Z$. Fix polynomials $u,v$ with $u\cdot\mathrm{rootPart}+v\cdot\mathrm{rootCompl}=1$ (chosen by the axiom of choice from the coprimality). Then
--   $$y_{\mathcal Z}=(v\cdot\mathrm{rootCompl})(\mathsf S)\,y .$$
--   When $y$ satisfies the monic polynomial $P$, this is the unique sequence that satisfies $\prod_{\lambda\in\mathcal Z}(z-\lambda)^{m_\lambda}$ and for which $y-y_{\mathcal Z}$ satisfies $\prod_{\lambda\notin\mathcal Z}(z-\lambda)^{m_\lambda}$. In the notation (3.3) it is $\sum_{\lambda\in\mathcal Z}p_\lambda(k)\lambda^k$.
--
--   Minimal polynomials and components are used throughout: Lemma 3.2 (nonsingular Hankel matrices), Corollary 5.3 (small components have few roots), the retained component $y_{\rm ret}$ of Lemma 6.3, $v_{\rm near}$ in Lemma 7.4, and the inner component in Lemma 8.1.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.3 (minimal polynomial, components, Lemma 3.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/MinimalPolynomial.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- `P` is the minimal polynomial of the two-sided sequence `y`: it is monic, `y`
satisfies it, and it divides every polynomial that `y` satisfies. -/
def IsMinimalPolynomial (y : ℤ → K) (P : K[X]) : Prop :=
  P.Monic ∧ TwoSidedPolynomialRecurrence y P ∧
    ∀ Q : K[X], TwoSidedPolynomialRecurrence y Q → P ∣ Q

/-- The Hankel matrix `(y_{k+i+j})_{0 ≤ i,j < d}` of a two-sided sequence. -/
def twoSidedHankel (y : ℤ → K) (k : ℤ) (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ y (k + i.val + j.val)

/-- The factor of `P` on a finite set of points, with multiplicity. -/
noncomputable def rootPart (P : ℂ[X]) (Z : Finset ℂ) : ℂ[X] :=
  ∏ a ∈ Z, (X - C a) ^ P.rootMultiplicity a

/-- The factor of `P` on its roots outside a finite set, with multiplicity. -/
noncomputable def rootCompl (P : ℂ[X]) (Z : Finset ℂ) : ℂ[X] :=
  ∏ a ∈ P.roots.toFinset \ Z, (X - C a) ^ P.rootMultiplicity a

theorem isCoprime_rootPart_rootCompl (P : ℂ[X]) (Z : Finset ℂ) :
    IsCoprime (rootPart P Z) (rootCompl P Z) := by
  classical
  apply IsCoprime.prod_left
  intro a ha
  apply IsCoprime.prod_right
  intro b hb
  apply IsCoprime.pow
  apply isCoprime_X_sub_C_of_isUnit_sub
  apply isUnit_iff_ne_zero.mpr
  rw [sub_ne_zero]
  rintro rfl
  exact (Finset.mem_sdiff.mp hb).2 ha

/-- The component of `y` on the roots of `P` in `Z`: if `u (rootPart) + v (rootCompl) = 1`,
it is `(v · rootCompl)(S) y`. For a solution of a monic `P`, this is the unique
summand annihilated by `rootPart P Z` in a decomposition `y = y_Z + y'` with `y'`
annihilated by `rootCompl P Z` (see `seqComponent_spec`). -/
noncomputable def seqComponent (P : ℂ[X]) (Z : Finset ℂ) (y : ℤ → ℂ) : ℤ → ℂ :=
  aeval sequenceShift
    (Classical.choose (Classical.choose_spec (isCoprime_rootPart_rootCompl P Z)) *
      rootCompl P Z) y

end SymBoolFunc


