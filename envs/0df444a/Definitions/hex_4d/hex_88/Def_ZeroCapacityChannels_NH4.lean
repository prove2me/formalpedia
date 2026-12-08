-- Prove2me | Definitions.hex_4d.hex_88.Def_ZeroCapacityChannels_NH4
-- name    : ZeroCapacityChannels_NH4
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:59.999985+00:00
-- url     : https://prove2.me/theorems/4d88dd8a-1dd3-57f7-abaa-892d3f1380b1
-- title:
--   The printed four-dimensional channel $N_H^{(4)}$ (six Kraus matrices) and its two-state ensemble
-- statement:
--   The channel $N_H^{(4)}$ of SOM p. 4, as printed, has input $A=A_1A_2$ (two qubits) and output $B$ (two qubits). Its six Kraus matrices are
--   $$\sqrt{q/2}\,I\otimes|0\rangle\langle0|,\quad \sqrt{q/2}\,Z\otimes|1\rangle\langle1|,\quad \sqrt{q/4}\,Z\otimes Y,\quad \sqrt{q/4}\,I\otimes X,\quad \sqrt{1-q}\,X\otimes M_0,\quad \sqrt{1-q}\,Y\otimes M_1,$$
--   where $q=\sqrt2/(1+\sqrt2)$, $X,Y,Z$ are the Pauli matrices, $M_0=\operatorname{diag}(\tfrac12\sqrt{2+\sqrt2},\tfrac12\sqrt{2-\sqrt2})$ and $M_1=\operatorname{diag}(\tfrac12\sqrt{2-\sqrt2},\tfrac12\sqrt{2+\sqrt2})$. The action is $N(\rho)=\sum_kN_k\rho N_k^\dagger$, with environment $\mathbb C^6$. The **printed ensemble** consists of two equiprobable states $\rho^A_x=|x\rangle\langle x|^{A_1}\otimes\tfrac12I^{A_2}$, $x\in\{0,1\}$.
--
--   **Formalization Note** This is a literal transcription: the first tensor factor acts on $A_1$, and the Kraus order and coefficients are as printed. The completeness relation $\sum_kN_k^\dagger N_k=I$ holds and is proved in the definition. Source note: numerically this printed channel is *not* PPT (the smallest eigenvalue of its Choi partial transpose is $-(1-1/\sqrt2)$), and the printed ensemble gives $I(X;B)-I(X;E)\approx-0.144$. The paper cites the channel from Horodecki–Pankowski–Horodecki–Horodecki (ref. 3), so the printed list is probably a transcription error. See the theorems that use it.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, SOM p. 4 (PDF 18)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, SOM p. 4
(PDF 18), "A four-dimensional private Horodecki channel": "The action of any channel `N` can be
written in Kraus form as `N(ρ) = ∑_k N_k ρ N_k†` … We denote the input of `N_H^(4)` as a tensor
product of two qubits `A = A1A2` and denote the output as `B`. This channel is specified by the
following six Kraus matrices:
`√(q/2) I ⊗ |0⟩⟨0|`, `√(q/2) Z ⊗ |1⟩⟨1|`, `√(q/4) Z ⊗ Y`, `√(q/4) I ⊗ X`, `√(1−q) X ⊗ M0`,
`√(1−q) Y ⊗ M1`. Here, `q = √2/(1+√2)`, while `X, Y` and `Z` are the usual Pauli matrices and
`M0 = diag(½√(2+√2), ½√(2−√2))`, `M1 = diag(½√(2−√2), ½√(2+√2))`. A lower bound of 0.02 on the
private capacity `P(N_H^(4))` is obtained via the ensemble consisting of two equiprobable states
`ρ^A_x = |x⟩⟨x|^{A1} ⊗ ½ I^{A2}`".

The Kraus list is transcribed literally: the first tensor factor acts on `A1`, the second on
`A2`; the output `B` is again two qubits (`Fin 2 × Fin 2`), and the environment is the Kraus
index `Fin 6`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace ZeroCapacityChannels

/-- `q = √2/(1+√2)` (SOM p. 4). -/
noncomputable def nh4q : ℝ := Real.sqrt 2 / (1 + Real.sqrt 2)

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
/-- `|0⟩⟨0|`. -/
def proj0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
/-- `|1⟩⟨1|`. -/
def proj1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
/-- `½√(2+√2)`. -/
noncomputable def nh4mPlus : ℝ := Real.sqrt (2 + Real.sqrt 2) / 2
/-- `½√(2−√2)`. -/
noncomputable def nh4mMinus : ℝ := Real.sqrt (2 - Real.sqrt 2) / 2
/-- `M0 = diag(½√(2+√2), ½√(2−√2))`. -/
noncomputable def nh4M0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(nh4mPlus : ℂ), 0; 0, (nh4mMinus : ℂ)]
/-- `M1 = diag(½√(2−√2), ½√(2+√2))`. -/
noncomputable def nh4M1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(nh4mMinus : ℂ), 0; 0, (nh4mPlus : ℂ)]
/-- `√(q/2)`. -/
noncomputable def nh4c2 : ℝ := Real.sqrt (nh4q / 2)
/-- `√(q/4)`. -/
noncomputable def nh4c4 : ℝ := Real.sqrt (nh4q / 4)
/-- `√(1−q)`. -/
noncomputable def nh4c1 : ℝ := Real.sqrt (1 - nh4q)

/-- The six printed Kraus matrices of `N_H^(4)` (SOM p. 4), in the printed order. -/
noncomputable def nh4Kraus : Fin 6 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![(nh4c2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ proj0),
    (nh4c2 : ℂ) • (pauliZ ⊗ₖ proj1),
    (nh4c4 : ℂ) • (pauliZ ⊗ₖ pauliY),
    (nh4c4 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX),
    (nh4c1 : ℂ) • (pauliX ⊗ₖ nh4M0),
    (nh4c1 : ℂ) • (pauliY ⊗ₖ nh4M1)]

/-- The channel `N_H^(4)` of SOM p. 4 with the printed Kraus list (input `A1A2`, output `B`,
environment `Fin 6`). The completeness relation `∑_k N_k† N_k = I` holds. -/
noncomputable def NH4 : WildeQIT.QChannel (Fin 2 × Fin 2) (Fin 2 × Fin 2) where
  ι := Fin 6
  K := nh4Kraus
  complete := by
    have hq0 : 0 ≤ nh4q := by unfold nh4q; positivity
    have hq1 : nh4q ≤ 1 := by
      unfold nh4q; rw [div_le_one (by positivity)]; linarith
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have e1 : nh4c2 * nh4c2 = nh4q / 2 := Real.mul_self_sqrt (by linarith)
    have e2 : nh4c4 * nh4c4 = nh4q / 4 := Real.mul_self_sqrt (by linarith)
    have e3 : nh4c1 * nh4c1 = 1 - nh4q := Real.mul_self_sqrt (by linarith)
    have e4 : nh4mPlus * nh4mPlus = (2 + Real.sqrt 2) / 4 := by
      unfold nh4mPlus
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; norm_num
    have e5 : nh4mMinus * nh4mMinus = (2 - Real.sqrt 2) / 4 := by
      unfold nh4mMinus
      rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith)]; norm_num
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Fin.sum_univ_six, nh4Kraus, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply,
      kroneckerMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [pauliX, pauliY, pauliZ, proj0, proj1, nh4M0, nh4M1, Complex.ext_iff] <;>
      nlinarith [e1, e2, e3, e4, e5]

/-- The printed ensemble of SOM p. 4: two equiprobable states `ρ^A_x = |x⟩⟨x|^{A1} ⊗ ½ I^{A2}`,
`x ∈ {0, 1}` (the diagonal matrix with entry `½` at `(x, j)`, `j ∈ {0,1}`). -/
noncomputable def nh4Ensemble : Ensemble (Fin 2 × Fin 2) where
  k := 2
  p := fun _ => 1 / 2
  ρ := fun x => Matrix.diagonal fun ij => if ij.1 = x then (1 / 2 : ℂ) else 0
  p_nonneg := fun _ => by norm_num
  p_sum := by norm_num
  ρ_density := by
    intro x
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun ij => ?_, ?_⟩
    · split_ifs
      · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.zero_le_real.mpr (by norm_num)
      · exact le_rfl
    · fin_cases x <;> simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

end ZeroCapacityChannels


