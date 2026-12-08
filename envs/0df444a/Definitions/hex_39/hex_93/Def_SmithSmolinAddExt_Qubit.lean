-- Prove2me | Definitions.hex_39.hex_93.Def_SmithSmolinAddExt_Qubit
-- name    : SmithSmolinAddExt_Qubit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:14.472601+00:00
-- url     : https://prove2.me/theorems/3993063c-7744-58a7-b6f9-5eb6655f5807
-- title:
--   Pauli matrices, Pauli channels, the depolarizing channel $\mathcal N_p$, the qubit channel $\mathcal N_{(u,v)}$ and the BB84 channel $\mathcal N^{BB84}_q$
-- statement:
--   A qubit is $\mathbb C^2$ with basis $|0\rangle,|1\rangle$; $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix}$, $Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$.
--
--   * A **Pauli channel** $\rho\mapsto\sum_{\sigma\in\{I,X,Y,Z\}}w_\sigma\,\sigma\rho\sigma$, $w$ a probability vector (Kraus operators $\sqrt{w_\sigma}\sigma$).
--   * The **depolarizing channel** $\mathcal N_p(\rho)=(1-p)\rho+\frac p3X\rho X+\frac p3Y\rho Y+\frac p3Z\rho Z$ for $p\in[0,1]$, and the same formula as a map on operators for every real $p$.
--   * $\mathcal N_{(u,v)}$, real $u,v$, with Kraus operators $A_+=\begin{pmatrix}\cos\frac{v-u}2&0\\0&\cos\frac{v+u}2\end{pmatrix}$, $A_-=\begin{pmatrix}0&\sin\frac{v+u}2\\\sin\frac{v-u}2&0\end{pmatrix}$ (Eqs. (20)-(21)).
--   * **Amplitude damping** $\mathcal N^{ad}_\gamma$ (Eqs. (40)-(41)) is the published `WildeQIT.EADamping.ampDamp`.
--   * The **BB84 channel** $\mathcal N^{BB84}_q(\rho)=(1-q)^2\rho+q(1-q)X\rho X+q(1-q)Z\rho Z+q^2Y\rho Y$, $q\in[0,1]$ (Eqs. (42)-(43)).
--
--   **Formalization Note** Parameters are restricted to the ranges where the maps are channels ($p,\gamma,q\in[0,1]$); the completeness relations are proved.
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Section IV.A and Eqs. (20)-(21), PDF p. 3; Eqs. (40)-(43), PDF p. 5

import Mathlib
import Definitions.hex_5d.hex_15.Def_SmithSmolinAddExt_Flagged
import Definitions.hex_bf.hex_43.Def_WildeQIT_EADamping_ampDamp

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Section IV
(PDF pp. 3, 5): Pauli matrices, the depolarizing channel `N_p` (Section IV.A), the qubit channel
`N_(u,v)` of Eqs. (20)-(21) and the
BB84 channel `N^BB84_q` of Eqs. (42)-(43).

A qubit is `ℂ^(Fin 2)`, basis `|0⟩, |1⟩`. The amplitude damping channel `N^ad_γ` of Eqs. (40)-(41)
(Kraus operators `[[1, 0], [0, √(1 − γ)]]`, `[[0, √γ], [0, 0]]`) is the published
`WildeQIT.EADamping.ampDamp`, imported here.
-/

open Matrix

namespace SmithSmolinAddExt

open WildeQIT

/-- Pauli matrix `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli matrix `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli matrix `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Pauli matrices `{I, X, Y, Z}` in this order. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, pauliX, pauliY, pauliZ]

lemma pauli_conjTranspose_mul_self (i : Fin 4) : (pauli i)ᴴ * pauli i = 1 := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

/-- **Pauli channel** `ρ ↦ Σ_σ w_σ σ ρ σ` with weights `w = (w_I, w_X, w_Y, w_Z)`, Kraus operators
`√w_σ σ`. -/
noncomputable def pauliChannel (w : ProbVec (Fin 4)) : QChannel (Fin 2) (Fin 2) where
  ι := Fin 4
  K i := (Real.sqrt (w.p i) : ℂ) • pauli i
  complete := by
    have hs : ∀ i, (star (Real.sqrt (w.p i) : ℂ)) * (Real.sqrt (w.p i) : ℂ) = (w.p i : ℂ) := by
      intro i
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (w.nonneg i)]
    simp_rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      pauli_conjTranspose_mul_self, ← Finset.sum_smul, ← Complex.ofReal_sum, w.sum_eq_one,
      Complex.ofReal_one, one_smul]

/-- Weights `(1 − p, p/3, p/3, p/3)` of the depolarizing channel, for `p ∈ [0, 1]`. -/
noncomputable def depWeights (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : ProbVec (Fin 4) where
  p := ![1 - p, p / 3, p / 3, p / 3]
  nonneg i := by
    fin_cases i <;> simp <;> linarith [hp.1, hp.2]
  sum_eq_one := by simp [Fin.sum_univ_four]; ring

/-- **Depolarizing channel** with error probability `p ∈ [0, 1]` (Section IV.A, PDF p. 3):
`N_p(ρ) = (1 − p)ρ + (p/3) XρX + (p/3) YρY + (p/3) ZρZ`. -/
noncomputable def depolarizing (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : QChannel (Fin 2) (Fin 2) :=
  pauliChannel (depWeights p hp)

/-- The formula `(1 − p)ρ + (p/3) XρX + (p/3) YρY + (p/3) ZρZ` of the depolarizing channel
(Section IV.A, PDF p. 3), as a map on operators, for every real `p`. -/
noncomputable def depolarizingMap (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliX) +
    ((p / 3 : ℝ) : ℂ) • (pauliY * ρ * pauliY) + ((p / 3 : ℝ) : ℂ) • (pauliZ * ρ * pauliZ)

/-- The Kraus pair `[[c₁, 0], [0, c₂]]`, `[[0, s₂], [s₁, 0]]` (the shape of Eqs. (20)-(21)). -/
def krausPair (c₁ c₂ s₁ s₂ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(c₁ : ℂ), 0; 0, (c₂ : ℂ)], !![0, (s₂ : ℂ); (s₁ : ℂ), 0]]

lemma krausPair_complete {c₁ c₂ s₁ s₂ : ℝ} (h₁ : c₁ * c₁ + s₁ * s₁ = 1)
    (h₂ : c₂ * c₂ + s₂ * s₂ = 1) :
    ∑ i, (krausPair c₁ c₂ s₁ s₂ i)ᴴ * krausPair c₁ c₂ s₁ s₂ i = 1 := by
  have h₁' : (c₁ : ℂ) * c₁ + (s₁ : ℂ) * s₁ = 1 := by exact_mod_cast h₁
  have h₂' : (c₂ : ℂ) * c₂ + (s₂ : ℂ) * s₂ = 1 := by exact_mod_cast h₂
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [krausPair, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.conj_ofReal, h₁', h₂']

/-- **The qubit channel `N_(u,v)`** (Eqs. (20)-(21), PDF p. 3), Kraus operators
`A₊ = [[cos(½(v − u)), 0], [0, cos(½(v + u))]]` and
`A₋ = [[0, sin(½(v + u))], [sin(½(v − u)), 0]]`, for all real `u, v`. -/
noncomputable def Nuv (u v : ℝ) : QChannel (Fin 2) (Fin 2) where
  ι := Fin 2
  K := krausPair (Real.cos ((v - u) / 2)) (Real.cos ((v + u) / 2)) (Real.sin ((v - u) / 2))
    (Real.sin ((v + u) / 2))
  complete := krausPair_complete (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq])
    (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq])

/-- Weights `((1 − q)², q(1 − q), q², q(1 − q))` on `(I, X, Y, Z)` of the BB84 channel, for
`q ∈ [0, 1]`. -/
noncomputable def bb84Weights (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : ProbVec (Fin 4) where
  p := ![(1 - q) ^ 2, q * (1 - q), q ^ 2, q * (1 - q)]
  nonneg i := by
    have h1 : 0 ≤ 1 - q := by linarith [hq.2]
    fin_cases i <;> simp <;> first | positivity | exact mul_nonneg hq.1 h1
  sum_eq_one := by simp [Fin.sum_univ_four]; ring

/-- **The BB84 channel `N^BB84_q`** (Eqs. (42)-(43), PDF p. 5), `q ∈ [0, 1]` the bit error rate:
`N^BB84_q(ρ) = (1 − q)²ρ + q(1 − q) XρX + q(1 − q) ZρZ + q² YρY`. -/
noncomputable def NBB84 (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : QChannel (Fin 2) (Fin 2) :=
  pauliChannel (bb84Weights q hq)

end SmithSmolinAddExt


