-- Prove2me | Definitions.hex_8b.hex_97.Def_SmithSmolinAddExt_FlaggedExtensions
-- name    : SmithSmolinAddExt_FlaggedExtensions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:36.981431+00:00
-- url     : https://prove2.me/theorems/8b978754-b68e-579d-b5ef-b7e7c095d184
-- title:
--   The Clifford group modulo phase, the flagged depolarizing extension $\mathcal T^{dep}_{(u,v)}$ and the flagged BB84 extension $\mathcal T^{BB84}_q$
-- statement:
--   * The **single-qubit Clifford group modulo phase**: the 24 unitaries $\sigma r$ with $\sigma\in\{I,X,Y,Z\}$ and $r\in\{I,S,H,HS,SH,SHS\}$, $S=\mathrm{diag}(1,i)$, $H=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ — one representative of each Clifford unitary up to a global phase.
--   * $\mathcal T^{dep}_{(u,v)}(\rho)=\frac1{|C|}\sum_{c\in C}c^\dagger\mathcal N_{(u,v)}(c\rho c^\dagger)c\otimes|c\rangle\langle c|$, $|C|=24$ (Eq. (24)).
--   * $\gamma(q)=4q(1-q)$ and, for $q\in[0,1]$, $\mathcal T^{BB84}_q(\rho)=\frac12\mathcal N^{ad}_{\gamma(q)}(\rho)\otimes|0\rangle\langle0|+\frac12Y\mathcal N^{ad}_{\gamma(q)}(Y\rho Y)Y\otimes|1\rangle\langle1|$ (PDF p. 5).
--
--   **Formalization Note** The paper's $C$ ("the unitaries which map $\{I,X,Y,Z\}$ to itself under conjugation") is infinite as a set of matrices because of global phases; $c^\dagger\mathcal N(c\rho c^\dagger)c$ is phase-invariant, so the 24 representatives give the paper's channel with a 24-dimensional flag register, indexed by `Fin 4 × Fin 6`. That these 24 matrices are pairwise inequivalent modulo phase and map Paulis to $\pm$Paulis was checked numerically.
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Eq. (24), PDF p. 3; Section IV.B, PDF p. 5

import Mathlib
import Definitions.hex_39.hex_93.Def_SmithSmolinAddExt_Qubit

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1: the single-qubit
Clifford group and the flagged depolarizing extension `T^dep_(u,v)` of Eq. (24) (PDF p. 3), and the
flagged BB84 extension `T^BB84_q` (Section IV.B, PDF p. 5).
-/

open Matrix

namespace SmithSmolinAddExt

open WildeQIT

lemma mem_unitaryGroup_of_mul_conjTranspose {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : M * Mᴴ = 1) : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; simpa [Matrix.star_eq_conjTranspose] using h

/-- The Pauli matrices as elements of the unitary group. -/
noncomputable def pauliU (i : Fin 4) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauli i, mem_unitaryGroup_of_mul_conjTranspose (by
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
      simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply])⟩

/-- The phase gate `S = diag(1, i)`. -/
def phaseS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- The Hadamard gate `H = (1/√2) [[1, 1], [1, −1]]`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ);
     (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

lemma hadamard_mul_conjTranspose : hadamard * hadamardᴴ = 1 := by
  have hr : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  unfold hadamard
  generalize ((Real.sqrt 2)⁻¹ : ℝ) = r at hr ⊢
  have hr' : (r : ℂ) * r + r * r = 1 := by exact_mod_cast hr
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_ofReal, hr']

/-- `S` as an element of the unitary group. -/
noncomputable def phaseSU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨phaseS, mem_unitaryGroup_of_mul_conjTranspose (by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [phaseS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])⟩

/-- `H` as an element of the unitary group. -/
noncomputable def hadamardU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨hadamard, mem_unitaryGroup_of_mul_conjTranspose hadamard_mul_conjTranspose⟩

/-- Representatives `I, S, H, HS, SH, SHS` of the six cosets of the Pauli group in the Clifford
group modulo phase. -/
noncomputable def cliffordCosetRep : Fin 6 → Matrix.unitaryGroup (Fin 2) ℂ :=
  ![1, phaseSU, hadamardU, hadamardU * phaseSU, phaseSU * hadamardU,
    phaseSU * hadamardU * phaseSU]

/-- **The single-qubit Clifford group modulo phase** (Eq. (24), PDF p. 3: "the set of unitaries
which map `{I, X, Y, Z} → {I, X, Y, Z}` under conjugation"): the 24 unitaries `σ · r`, `σ` a Pauli
matrix and `r ∈ {I, S, H, HS, SH, SHS}`, one representative of each class modulo a global phase.
The flag register is indexed by `Fin 4 × Fin 6` (24 elements). -/
noncomputable def clifford (c : Fin 4 × Fin 6) : Matrix.unitaryGroup (Fin 2) ℂ :=
  pauliU c.1 * cliffordCosetRep c.2

/-- **The flagged depolarizing extension `T^dep_(u,v)`** (Eq. (24), PDF p. 3):
`T^dep_(u,v)(ρ) = (1/|C|) Σ_{c ∈ C} c† N_(u,v)(c ρ c†) c ⊗ |c⟩⟨c|`, `C` the 24-element Clifford
group modulo phase (`|C| = 24`), the flag the second tensor factor. -/
noncomputable def Tdep (u v : ℝ) : QChannel (Fin 2) (Fin 2 × (Fin 4 × Fin 6)) :=
  flagged (ProbVec.uniform (Fin 4 × Fin 6)) fun c => conjChannel (clifford c) (Nuv u v)

/-- `γ(q) = 4q(1 − q)` (PDF p. 5). -/
def gammaBB84 (q : ℝ) : ℝ := 4 * q * (1 - q)

lemma gammaBB84_mem {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : gammaBB84 q ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - q := by linarith [hq.2]
  refine ⟨by unfold gammaBB84; have := mul_nonneg hq.1 h1; linarith, ?_⟩
  unfold gammaBB84; nlinarith [sq_nonneg (2 * q - 1)]

/-- **The flagged BB84 extension `T^BB84_q`** (PDF p. 5), `q ∈ [0, 1]`:
`T^BB84_q(ρ) = ½ N^ad_{γ(q)}(ρ) ⊗ |0⟩⟨0| + ½ Y N^ad_{γ(q)}(YρY) Y ⊗ |1⟩⟨1|`, `γ(q) = 4q(1 − q)`. -/
noncomputable def TBB84 (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : QChannel (Fin 2) (Fin 2 × Fin 2) :=
  flagged (ProbVec.uniform (Fin 2))
    ![WildeQIT.EADamping.ampDamp (gammaBB84 q) (gammaBB84_mem hq),
      conjChannel (pauliU 2) (WildeQIT.EADamping.ampDamp (gammaBB84 q) (gammaBB84_mem hq))]

end SmithSmolinAddExt


