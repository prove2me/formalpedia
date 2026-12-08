-- Prove2me | Definitions.hex_81.hex_3a.Def_ZeroCapacityChannels_flaggedMixture
-- name    : ZeroCapacityChannels_flaggedMixture
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:58.965572+00:00
-- url     : https://prove2.me/theorems/813ae736-1edc-5f48-aa4c-2a5f335cae8f
-- title:
--   The flagged mixture $M_p=pN_H\otimes|0\rangle\langle0|+(1-p)A_e\otimes|1\rangle\langle1|$, swap-symmetric states and the displayed state $\rho^{AC}$
-- statement:
--   For two channels $\mathcal N:A\to B$ and $\mathcal A:A\to D$ with the same input and $0\le p\le1$, the **flagged mixture** (SOM p. 5) is
--   $$M_p=p\,\mathcal N\otimes|0\rangle\langle0|+(1-p)\,\mathcal A\otimes|1\rangle\langle1| .$$
--   With probability $p$ it applies $\mathcal N$ and otherwise $\mathcal A$, and it tells the receiver which channel was applied. $M_1=\mathcal N\otimes|0\rangle\langle0|$ and $M_0=\mathcal A\otimes|1\rangle\langle1|$. The paper's $M_p$ takes $\mathcal N=N_H$ and $\mathcal A=A_e$ on the same input ($A\simeq C$).
--
--   A state $\rho^{AC}$ on $A\otimes A$ is **symmetric under interchanging $A$ and $C$** when $\rho_{(x,y),(x',y')}=\rho_{(y,x),(y',x')}$. The displayed state of SOM p. 5 is
--   $$\rho^{AC}=\tfrac12\big(|0\rangle\langle0|^{A_1}\otimes|0\rangle\langle0|^{C_1}+|1\rangle\langle1|^{A_1}\otimes|1\rangle\langle1|^{C_1}\big)\otimes|\phi^+\rangle\langle\phi^+|^{A_2C_2},\qquad |\phi^+\rangle=\tfrac1{\sqrt2}(|00\rangle+|11\rangle),$$
--   with $A=A_1A_2$ and $C=C_1C_2$.
--
--   **Formalization Note** The flag is encoded as the direct sum $B\oplus D$ of the two output spaces: the first block is flag $0$ and the second flag $1$. The blocks are orthogonal, exactly like $X\otimes|0\rangle\langle0|$ and $Y\otimes|1\rangle\langle1|$, so the outputs may have different dimensions. The Kraus operators are $\sqrt p\,K_i$ into the first block and $\sqrt{1-p}\,L_j$ into the second. $p$ ranges over the unit interval. The displayed state is written on $(A_1,A_2),(C_1,C_2)$.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, SOM p. 5 (PDF 19)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, SOM p. 5
(PDF 19), "Nonconvexity of quantum capacity": "Fix a private Horodecki channel `N_H` and a
50%-erasure channel `A_e` such that the input `A` to `N_H` and the input `C` to `A_e` have the same
dimension, and such that there is a state `ρ^{AC}` which is symmetric under interchanging `A` and
`C` … Identifying `A ≃ C`, we define the channel `M_p = p N_H ⊗ |0⟩⟨0| + (1 − p) A_e ⊗ |1⟩⟨1|`
where `0 ≤ p ≤ 1`. With probability `p`, this channel applies `N_H` to the input and otherwise
applies `A_e`, while telling the receiver which channel was applied."
-/

open Matrix

namespace ZeroCapacityChannels

/-- The flagged mixture `M_p = p N ⊗ |0⟩⟨0| + (1 − p) A ⊗ |1⟩⟨1|` of two channels `N : A → B`
and `A : A → D` with the same input (SOM p. 5), for `p ∈ [0, 1]`. The flag tensor factor is
encoded as the direct sum `B ⊕ D` of the two output spaces: the `inl` block (flag `|0⟩`) carries
`p N(ρ)`, the `inr` block (flag `|1⟩`) carries `(1 − p) A(ρ)`, and the two blocks are orthogonal,
exactly as `X ⊗ |0⟩⟨0|` and `Y ⊗ |1⟩⟨1|` are. Kraus operators `√p K_i` into the first block and
`√(1−p) L_j` into the second. `M_1 = N ⊗ |0⟩⟨0|` and `M_0 = A ⊗ |1⟩⟨1|`. -/
noncomputable def flaggedMixture {a b d : Type} [Fintype a] [Fintype b] [Fintype d]
    [DecidableEq a] (N : WildeQIT.QChannel a b) (A : WildeQIT.QChannel a d) (p : unitInterval) :
    WildeQIT.QChannel a (b ⊕ d) where
  ι := N.ι ⊕ A.ι
  K := fun k => match k with
    | Sum.inl i => Matrix.of fun y x => match y with
        | Sum.inl y' => (Real.sqrt p : ℂ) * N.K i y' x
        | Sum.inr _ => 0
    | Sum.inr j => Matrix.of fun y x => match y with
        | Sum.inl _ => 0
        | Sum.inr y' => (Real.sqrt (1 - p) : ℂ) * A.K j y' x
  complete := by
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have e1 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have e2 : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = 1 - (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
    ext x x'
    have hN := congrFun (congrFun N.complete x) x'
    have hA := congrFun (congrFun A.complete x) x'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hN hA
    simp only [Fintype.sum_sum_type, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
      map_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [show (1 : Matrix a a ℂ) x x' =
        (p : ℂ) * ∑ c, ∑ j, star (N.K c j x) * N.K c j x' +
          (1 - (p : ℂ)) * ∑ c, ∑ j, star (A.K c j x) * A.K c j x' by rw [hN, hA]; ring]
    simp only [Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
    · rw [← e1]; simp only [Complex.star_def]; ring
    · rw [← e2]; simp only [Complex.star_def]; ring

/-- `ρ^{AC}` is symmetric under interchanging `A` and `C` (both indexed by `a`):
`ρ_{(x,y),(x',y')} = ρ_{(y,x),(y',x')}`. -/
def IsSwapSymmetric {a : Type} (ρ : Matrix (a × a) (a × a) ℂ) : Prop :=
  ρ.submatrix Prod.swap Prod.swap = ρ

/-- The state of SOM p. 5,
`ρ^{AC} = ½ (|0⟩⟨0|^{A1} ⊗ |0⟩⟨0|^{C1} + |1⟩⟨1|^{A1} ⊗ |1⟩⟨1|^{C1}) ⊗ |φ+⟩⟨φ+|^{A2C2}` with
`|φ+⟩ = (|00⟩ + |11⟩)/√2`, `A = A1A2`, `C = C1C2`, on `A ⊗ C` ordered as `(A1, A2), (C1, C2)`:
the entry at `((a1,a2),(c1,c2)), ((a1',a2'),(c1',c2'))` is
`½ [a1 = c1 = a1' = c1'] · ½ [a2 = c2] [a2' = c2']`. -/
noncomputable def rhoAC4 : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun ac ac' =>
    (if ac.1.1 = ac.2.1 ∧ ac'.1.1 = ac'.2.1 ∧ ac.1.1 = ac'.1.1 then (1 / 2 : ℂ) else 0) *
      (if ac.1.2 = ac.2.2 ∧ ac'.1.2 = ac'.2.2 then (1 / 2 : ℂ) else 0)

end ZeroCapacityChannels


