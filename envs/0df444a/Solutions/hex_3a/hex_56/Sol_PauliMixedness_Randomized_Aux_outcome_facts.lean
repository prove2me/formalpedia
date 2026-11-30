-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.outcome_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:08.119073+00:00
-- url     : https://prove2.me/submissions/4c3734fa-9bf4-4b52-8b93-4d42910bf9fe

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel

open scoped BigOperators Matrix ComplexOrder

namespace PMAux.OF
open PauliMixedness.Randomized

lemma sum_zmod2 (g : ZMod 2 → ℂ) : ∑ b : ZMod 2, g b = g 0 + g 1 := by
  exact Fin.sum_univ_two g

lemma sum_zmod2R (g : ZMod 2 → ℝ) : ∑ b : ZMod 2, g b = g 0 + g 1 := by
  exact Fin.sum_univ_two g

lemma sign_zero : sign (0 : ZMod 2) = 1 := by simp [sign]
lemma sign_one : sign (1 : ZMod 2) = -1 := by
  have h : ZMod.val (1 : ZMod 2) = 1 := rfl
  simp only [sign, h]; norm_num

lemma sign_sq (b : ZMod 2) : sign b * sign b = 1 := by
  fin_cases b
  · show sign 0 * sign 0 = 1
    rw [sign_zero]; norm_num
  · show sign 1 * sign 1 = 1
    rw [sign_one]; norm_num

lemma localPauli_herm (a : Fin 4) : (localPauli a)ᴴ = localPauli a := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [localPauli, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply]

lemma localPauli_sq (a : Fin 4) : localPauli a * localPauli a = 1 := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [localPauli, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma localPauli_trace (a : Fin 4) (ha : a ≠ 0) : (localPauli a).trace = 0 := by
  fin_cases a
  · exact absurd rfl ha
  all_goals simp [localPauli, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.trace, Fintype.sum_bool]

lemma kronAll_apply {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) (I J : QAlgorithms.Qubits N) :
    QAlgorithms.kronAll M I J = ∏ q, M q (I q) (J q) := rfl

lemma kronAll_mul {N : ℕ} (A B : Fin N → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll A * QAlgorithms.kronAll B = QAlgorithms.kronAll (fun q => A q * B q) := by
  ext I J
  simp only [Matrix.mul_apply, kronAll_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ (fun K => ?_)
  rw [Finset.prod_mul_distrib]

lemma kronAll_conjTranspose {N : ℕ} (A : Fin N → Matrix Bool Bool ℂ) :
    (QAlgorithms.kronAll A)ᴴ = QAlgorithms.kronAll (fun q => (A q)ᴴ) := by
  ext I J
  simp only [Matrix.conjTranspose_apply, kronAll_apply]
  rw [star_prod]

lemma kronAll_trace {N : ℕ} (A : Fin N → Matrix Bool Bool ℂ) :
    (QAlgorithms.kronAll A).trace = ∏ q, (A q).trace := by
  simp only [Matrix.trace, Matrix.diag, kronAll_apply]
  rw [Fintype.prod_sum]

/-- local factor of the basis effect -/
noncomputable def eff1 {N : ℕ} (P : Setting N) (x : Cube N) (j : Fin N) : Matrix Bool Bool ℂ :=
  (2 : ℂ)⁻¹ • (1 + (sign (x j) : ℂ) • localPauli ⟨(P j).val + 1, by omega⟩)

lemma basisEffect_eq {N : ℕ} (P : Setting N) (x : Cube N) :
    basisEffect P x = QAlgorithms.kronAll (eff1 P x) := rfl

lemma eff1_herm {N : ℕ} (P : Setting N) (x : Cube N) (j : Fin N) : (eff1 P x j)ᴴ = eff1 P x j := by
  unfold eff1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, localPauli_herm]
  simp [Complex.conj_ofReal]

lemma eff1_sq {N : ℕ} (P : Setting N) (x : Cube N) (j : Fin N) : eff1 P x j * eff1 P x j = eff1 P x j := by
  unfold eff1
  set s : ℂ := (sign (x j) : ℂ)
  set σ := localPauli ⟨(P j).val + 1, by omega⟩
  have hs : s * s = 1 := by
    simp only [s]; exact_mod_cast sign_sq (x j)
  have hσ : σ * σ = 1 := localPauli_sq _
  have h : (1 + s • σ) * (1 + s • σ) = (2 : ℂ) • (1 + s • σ) := by
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      smul_mul_smul_comm, hs, hσ, one_smul, two_smul]
    abel
  rw [smul_mul_smul_comm, h, smul_smul]
  congr 1; norm_num

lemma eff1_trace {N : ℕ} (P : Setting N) (x : Cube N) (j : Fin N) : (eff1 P x j).trace = 1 := by
  unfold eff1
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, localPauli_trace _ (by
    intro h; have := congrArg Fin.val h; simp at this)]
  simp [Matrix.trace, Fintype.sum_bool]

lemma basisEffect_herm {N : ℕ} (P : Setting N) (x : Cube N) : (basisEffect P x)ᴴ = basisEffect P x := by
  rw [basisEffect_eq, kronAll_conjTranspose]
  simp_rw [eff1_herm]

lemma basisEffect_sq {N : ℕ} (P : Setting N) (x : Cube N) :
    basisEffect P x * basisEffect P x = basisEffect P x := by
  rw [basisEffect_eq, kronAll_mul]
  simp_rw [eff1_sq]

lemma pauliOn_eq {N : ℕ} (P : Setting N) (S : Finset (Fin N)) :
    pauliOn P S = QAlgorithms.kronAll
      (fun j => if j ∈ S then localPauli ⟨(P j).val + 1, by omega⟩ else 1) := by
  unfold pauliOn wordMatrix
  congr 1; funext j
  by_cases h : j ∈ S
  · simp [h]
  · simp [h, localPauli]

lemma pauliOn_herm {N : ℕ} (P : Setting N) (S : Finset (Fin N)) : (pauliOn P S)ᴴ = pauliOn P S := by
  rw [pauliOn_eq, kronAll_conjTranspose]
  congr 1; funext j
  split_ifs <;> simp [localPauli_herm]

lemma pauliOn_empty {N : ℕ} (P : Setting N) : pauliOn P ∅ = 1 := by
  rw [pauliOn_eq]
  ext I J
  simp only [Finset.notMem_empty, if_false, kronAll_apply, Matrix.one_apply]
  by_cases h : I = J
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, I q ≠ J q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- Expansion of the basis effect in the Pauli words P^S. -/
lemma basisEffect_expand {N : ℕ} (P : Setting N) (x : Cube N) :
    basisEffect P x = ((2 : ℂ)^N)⁻¹ • ∑ S : Finset (Fin N), (chi S x : ℂ) • pauliOn P S := by
  ext I J
  rw [basisEffect_eq, kronAll_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [eff1, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  congr 1
  simp_rw [add_comm ((1 : Matrix Bool Bool ℂ) (I _) (J _))]
  rw [Finset.prod_add, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [pauliOn_eq, kronAll_apply, chi]
  push_cast
  have he : ∀ q, (if q ∈ S then localPauli ⟨(P q).val + 1, by omega⟩ else (1 : Matrix Bool Bool ℂ)) (I q) (J q)
      = if q ∈ S then localPauli ⟨(P q).val + 1, by omega⟩ (I q) (J q) else (1 : Matrix Bool Bool ℂ) (I q) (J q) := by
    intro q; split_ifs <;> rfl
  rw [Finset.prod_congr rfl (fun q _ => he q), Finset.prod_ite, Finset.prod_mul_distrib]
  have h1 : Finset.univ.filter (fun q => q ∈ S) = S := by ext j; simp
  have h2 : Finset.univ.filter (fun q => q ∉ S) = Finset.univ \ S := by ext j; simp
  rw [h1, h2]
  ring

lemma trace_herm_real {ι : Type*} [Fintype ι] (A ρ : Matrix ι ι ℂ) (hA : Aᴴ = A) (hρ : ρᴴ = ρ) :
    (((A * ρ).trace.re : ℝ) : ℂ) = (A * ρ).trace := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have h : star ((A * ρ).trace) = (A * ρ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hρ, Matrix.trace_mul_comm]
    have := congrArg Complex.im h
    simp at this
    linarith

lemma outcome_trace {N : ℕ} (ρ : Operator N) (P : Setting N) (x : Cube N) :
    (basisEffect P x * ρ).trace =
      ((2 : ℂ)^N)⁻¹ * ∑ S : Finset (Fin N), (pauliOn P S * ρ).trace * (chi S x : ℂ) := by
  rw [basisEffect_expand, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

lemma outcome_complex {N : ℕ} (ρ : Operator N) (hρ : ρᴴ = ρ) (P : Setting N) (x : Cube N) :
    (outcomeMass ρ P x : ℂ) = ((2 : ℂ)^N)⁻¹ *
      ∑ S : Finset (Fin N), (pauliOn P S * ρ).trace * (chi S x : ℂ) := by
  unfold outcomeMass QAlgorithms.effectProb
  rw [trace_herm_real _ _ (basisEffect_herm P x) hρ, outcome_trace]

lemma outcome_real {N : ℕ} (ρ : Operator N) (hρ : ρᴴ = ρ) (P : Setting N) (x : Cube N) :
    outcomeMass ρ P x = ((2 : ℝ)^N)⁻¹ * ∑ S : Finset (Fin N), basisCoeff ρ P S * chi S x := by
  have h := outcome_complex ρ hρ P x
  have h2 : ((((2 : ℝ)^N)⁻¹ * ∑ S : Finset (Fin N), basisCoeff ρ P S * chi S x : ℝ) : ℂ) =
      ((2 : ℂ)^N)⁻¹ * ∑ S : Finset (Fin N), (pauliOn P S * ρ).trace * (chi S x : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    unfold basisCoeff QAlgorithms.effectProb
    rw [trace_herm_real _ _ (pauliOn_herm P S) hρ]
  exact_mod_cast h.trans h2.symm

lemma chi_orth {N : ℕ} (S T : Finset (Fin N)) :
    ∑ x : Cube N, chi S x * chi T x = if S = T then (2 : ℝ)^N else 0 := by
  have h : ∀ x : Cube N, chi S x * chi T x =
      ∏ j, ((if j ∈ S then sign (x j) else 1) * (if j ∈ T then sign (x j) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, chi, chi, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j b => (if j ∈ S then sign b else 1) * (if j ∈ T then sign b else 1))]
  have h1 : ∀ j, ∑ b : ZMod 2, (if j ∈ S then sign b else 1) * (if j ∈ T then sign b else 1) =
      if (j ∈ S ↔ j ∈ T) then 2 else 0 := by
    intro j
    rw [sum_zmod2R, sign_zero, sign_one]
    by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT] <;> norm_num
  simp_rw [h1]
  split_ifs with hST
  · subst hST; simp
  · obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ S ↔ j ∈ T) := by
      by_contra hc; push Not at hc; exact hST (Finset.ext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end PMAux.OF

open PauliMixedness.Randomized in
theorem solution (N : ℕ) (hN : 1 ≤ N) :
    (∀ ρ : Operator N, QAlgorithms.IsDensityMatrix ρ → ∀ P : Setting N,
      (∀ x, 0 ≤ outcomeMass ρ P x) ∧ (∑ x, outcomeMass ρ P x = 1) ∧
      ∀ S : Finset (Fin N), ∑ x, outcomeMass ρ P x * chi S x = basisCoeff ρ P S) ∧
    (∀ (P : Setting N) (x : Cube N), outcomeMass (maximallyMixed N) P x = ((2 : ℝ)^N)⁻¹) := by
  refine ⟨fun ρ hρ P => ?_, fun P x => ?_⟩
  · have hH : ρᴴ = ρ := hρ.1.1
    have hchar : ∀ T : Finset (Fin N), ∑ x, outcomeMass ρ P x * chi T x = basisCoeff ρ P T := by
      intro T
      simp_rw [PMAux.OF.outcome_real ρ hH P, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ S : Finset (Fin N), ∑ x : Cube N, ((2:ℝ)^N)⁻¹ * (basisCoeff ρ P S * chi S x) * chi T x
          = ((2:ℝ)^N)⁻¹ * basisCoeff ρ P S * (if S = T then (2 : ℝ)^N else 0) := by
        intro S
        rw [← PMAux.OF.chi_orth S T, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_); ring
      rw [Finset.sum_congr rfl (fun S _ => this S)]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp
    have h0 : basisCoeff ρ P ∅ = 1 := by
      simp only [basisCoeff, QAlgorithms.effectProb, PMAux.OF.pauliOn_empty, Matrix.one_mul,
        hρ.2, Complex.one_re]
    refine ⟨fun x => ?_, ?_, hchar⟩
    · unfold outcomeMass QAlgorithms.effectProb
      set M := basisEffect P x
      have hM : Mᴴ = M := PMAux.OF.basisEffect_herm P x
      have hMM : M * M = M := PMAux.OF.basisEffect_sq P x
      have htr : (M * ρ).trace = (M * ρ * Mᴴ).trace := by
        rw [hM, Matrix.trace_mul_comm (M * ρ) M, ← Matrix.mul_assoc, hMM]
      rw [htr]
      have hpsd := hρ.1.mul_mul_conjTranspose_same M
      exact (Complex.le_def.1 hpsd.trace_nonneg).1
    · have := hchar ∅
      simp only [chi, Finset.prod_empty, mul_one] at this
      rw [this, h0]
  · unfold outcomeMass QAlgorithms.effectProb maximallyMixed
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, PMAux.OF.basisEffect_eq,
      PMAux.OF.kronAll_trace]
    simp only [PMAux.OF.eff1_trace, Finset.prod_const_one, smul_eq_mul, mul_one]
    have : ((2 : ℂ)^N)⁻¹ = ((((2 : ℝ)^N)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
