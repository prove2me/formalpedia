-- Prove2me | solution 1 for SparseTCount.corollary_5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:16:00.782185+00:00
-- url     : https://prove2.me/submissions/19dfcf1b-96ea-4089-89c6-301298090e35
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM
import Theorems.hex_d9.hex_eb.Thm_SparseTCount_theorem_5_1
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open scoped Kronecker Matrix ComplexOrder

namespace A8ST

open SparseTCount QAlgorithms ConstOverheadCompile.Main

section Ecount

variable {S : Set Gate} {n : ℕ}

lemma ec_add (P : Set Gate) (A : AdaptiveCircuit S n) :
    ∀ σ τ : Matrix (Qubits n) (Qubits n) ℂ,
      AdaptiveCircuit.expectedCountIn P A (σ + τ) =
        AdaptiveCircuit.expectedCountIn P A σ + AdaptiveCircuit.expectedCountIn P A τ := by
  induction A with
  | done => intro σ τ; simp [AdaptiveCircuit.expectedCountIn]
  | gate g k ih =>
    intro σ τ
    simp only [AdaptiveCircuit.expectedCountIn]
    rw [Matrix.mul_add, Matrix.add_mul, ih]
    split_ifs
    · rw [Matrix.trace_add, Complex.add_re]; ring
    · ring
  | measure q k ih =>
    intro σ τ
    simp only [AdaptiveCircuit.expectedCountIn]
    rw [Matrix.mul_add, Matrix.add_mul, ih, Matrix.mul_add, Matrix.add_mul, ih]
    ring

lemma ec_smul (P : Set Gate) (A : AdaptiveCircuit S n) :
    ∀ (r : ℝ) (σ : Matrix (Qubits n) (Qubits n) ℂ),
      AdaptiveCircuit.expectedCountIn P A (r • σ) = r * AdaptiveCircuit.expectedCountIn P A σ := by
  induction A with
  | done => intro r σ; simp [AdaptiveCircuit.expectedCountIn]
  | gate g k ih =>
    intro r σ
    simp only [AdaptiveCircuit.expectedCountIn]
    rw [Matrix.mul_smul, Matrix.smul_mul, ih]
    split_ifs
    · rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; ring
    · ring
  | measure q k ih =>
    intro r σ
    simp only [AdaptiveCircuit.expectedCountIn]
    rw [Matrix.mul_smul, Matrix.smul_mul, ih, Matrix.mul_smul, Matrix.smul_mul, ih]
    ring

/-- The expected count as an additive map. -/
noncomputable def ecHom (P : Set Gate) (A : AdaptiveCircuit S n) :
    Matrix (Qubits n) (Qubits n) ℂ →+ ℝ :=
  AddMonoidHom.mk' (AdaptiveCircuit.expectedCountIn P A) (ec_add P A)

lemma ec_bound (P : Set Gate) (A : AdaptiveCircuit S n) : ∃ K : ℝ,
    ∀ σ : Matrix (Qubits n) (Qubits n) ℂ, (∀ i j, ‖σ i j‖ ≤ 1) →
      AdaptiveCircuit.expectedCountIn P A σ ≤ K := by
  classical
  refine ⟨∑ i, ∑ j, (|AdaptiveCircuit.expectedCountIn P A (Matrix.single i j 1)| +
    |AdaptiveCircuit.expectedCountIn P A (Matrix.single i j Complex.I)|), ?_⟩
  intro σ hσ
  have hdec : σ = ∑ i, ∑ j, (((σ i j).re : ℝ) • Matrix.single i j (1 : ℂ) +
      ((σ i j).im : ℝ) • Matrix.single i j Complex.I) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a (fun i _ hi => by
      apply Finset.sum_eq_zero; intro j _; simp [hi]) (by simp)]
    rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
    simp only [and_self, if_true, Complex.real_smul, mul_one]
    apply Complex.ext <;> simp
  have hE : ∀ τ : Matrix (Qubits n) (Qubits n) ℂ,
      AdaptiveCircuit.expectedCountIn P A τ = ecHom P A τ := fun τ => rfl
  rw [hdec, hE, map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [map_add, ← hE, ← hE, ec_smul, ec_smul]
  have h1 : |(σ i j).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) (hσ i j)
  have h2 : |(σ i j).im| ≤ 1 := le_trans (Complex.abs_im_le_norm _) (hσ i j)
  have e1 : (σ i j).re * AdaptiveCircuit.expectedCountIn P A (Matrix.single i j 1) ≤
      |AdaptiveCircuit.expectedCountIn P A (Matrix.single i j 1)| := by
    calc _ ≤ |(σ i j).re * AdaptiveCircuit.expectedCountIn P A (Matrix.single i j 1)| := le_abs_self _
      _ = |(σ i j).re| * |AdaptiveCircuit.expectedCountIn P A (Matrix.single i j 1)| := abs_mul _ _
      _ ≤ 1 * |AdaptiveCircuit.expectedCountIn P A (Matrix.single i j 1)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := one_mul _
  have e2 : (σ i j).im * AdaptiveCircuit.expectedCountIn P A (Matrix.single i j Complex.I) ≤
      |AdaptiveCircuit.expectedCountIn P A (Matrix.single i j Complex.I)| := by
    calc _ ≤ |(σ i j).im * AdaptiveCircuit.expectedCountIn P A (Matrix.single i j Complex.I)| :=
          le_abs_self _
      _ = |(σ i j).im| * |AdaptiveCircuit.expectedCountIn P A (Matrix.single i j Complex.I)| :=
          abs_mul _ _
      _ ≤ 1 * |AdaptiveCircuit.expectedCountIn P A (Matrix.single i j Complex.I)| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = _ := one_mul _
  linarith

end Ecount

/-- Entries of a density operator are bounded by one. -/
lemma density_entry {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (i j : ι) : ‖ρ i j‖ ≤ 1 := by
  obtain ⟨hpsd, htr⟩ := hρ
  have hdiag : ∀ a, 0 ≤ (ρ a a).re ∧ (ρ a a).im = 0 := by
    intro a
    have := hpsd.diag_nonneg (i := a)
    exact ⟨(Complex.nonneg_iff.mp this).1, (Complex.nonneg_iff.mp this).2.symm⟩
  have hdle : ∀ a, (ρ a a).re ≤ 1 := by
    intro a
    have hsum : ∑ b, (ρ b b).re = 1 := by
      have := congrArg Complex.re htr
      rw [Matrix.trace, Complex.re_sum] at this
      simpa using this
    rw [← hsum]
    exact Finset.single_le_sum (fun b _ => (hdiag b).1) (Finset.mem_univ a)
  by_cases hij : i = j
  · subst hij
    have : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (by simp [(hdiag i).2])
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiag i).1]
    exact hdle i
  · -- 2 × 2 principal minor
    have hsub := hpsd.submatrix (![i, j] : Fin 2 → ι)
    have hdet := hsub.det_nonneg
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at hdet
    have hherm : ρ j i = star (ρ i j) := by
      have := hpsd.1.apply j i
      rw [← this]
    rw [hherm] at hdet
    have hre := (Complex.nonneg_iff.mp hdet).1
    have hii : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (by simp [(hdiag i).2])
    have hjj : ρ j j = ((ρ j j).re : ℂ) := Complex.ext rfl (by simp [(hdiag j).2])
    rw [hii, hjj] at hre
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
    have hn : ‖ρ i j‖ ^ 2 = (ρ i j).re ^ 2 + (ρ i j).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hprod : (ρ i i).re * (ρ j j).re ≤ 1 := by
      have := mul_le_mul (hdle i) (hdle j) (hdiag j).1 (by norm_num)
      linarith
    have hsq : ‖ρ i j‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg (ρ i j)]

section Mono

lemma reg3_inj {n m a : ℕ} {x x' : Qubits n} {z z' : Qubits m} {w w' : Qubits a}
    (h : reg3 x z w = reg3 x' z' w') : x = x' := by
  funext i
  have := congrFun h (Fin.castAdd a (Fin.castAdd m i))
  simpa [reg3, Fin.append_left] using this

lemma basisProj_mul {q : ℕ} (B B' : Set (Qubits q)) (h : B ⊆ B') :
    basisProj B' * basisProj B = basisProj B := by
  classical
  unfold basisProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hx : x ∈ B
  · rw [if_pos (h hx), if_pos hx, one_mul]
  · rw [if_neg hx, mul_zero]

lemma basisProj_mul' {q : ℕ} (B B' : Set (Qubits q)) (h : B ⊆ B') :
    basisProj B * basisProj B' = basisProj B := by
  classical
  unfold basisProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hx : x ∈ B
  · rw [if_pos (h hx), if_pos hx, mul_one]
  · rw [if_neg hx, zero_mul]

lemma basisProj_adj {q : ℕ} (B : Set (Qubits q)) : (basisProj B)ᴴ = basisProj B := by
  classical
  unfold basisProj
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma qromInputs_mono {n m a : ℕ} (S T : Set (Qubits n)) (h : S ⊆ T) :
    qromInputs (m := m) (a := a) S ⊆ qromInputs (m := m) (a := a) T := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

lemma ideal_mul_proj {n m a : ℕ} (d : DataVec n m) (S : Set (Qubits n)) :
    qromIdeal (a := a) d Set.univ * basisProj (qromInputs (m := m) (a := a) S) = qromIdeal d S := by
  classical
  ext y z
  unfold basisProj
  rw [Matrix.mul_diagonal]
  unfold qromIdeal
  simp only [Matrix.of_apply, Set.mem_univ, true_and]
  by_cases hz : z ∈ qromInputs (m := m) (a := a) S
  · rw [if_pos hz, mul_one]
    obtain ⟨x0, hx0, rfl⟩ := hz
    congr 1
    apply propext
    constructor
    · rintro ⟨x, hzx, hyx⟩
      have := reg3_inj hzx
      subst this
      exact ⟨x0, hx0, hzx, hyx⟩
    · rintro ⟨x, _, hzx, hyx⟩
      exact ⟨x, hzx, hyx⟩
  · rw [if_neg hz, mul_zero]
    rw [if_neg]
    rintro ⟨x, hx, hzx, _⟩
    exact hz ⟨x, hx, hzx⟩

lemma qrom_mono {n m a : ℕ} (A : ACircuit (n + m + a)) (d : DataVec n m) (S : Set (Qubits n))
    (ε : ℝ) (h : IsAdaptiveQROM A d Set.univ ε) : IsAdaptiveQROM A d S ε := by
  unfold IsAdaptiveQROM DiamondCloseOn at *
  intro k hk X hX
  set PS := basisProj (qromInputs (m := m) (a := a) S) with hPS
  set PU := basisProj (qromInputs (m := m) (a := a) (Set.univ : Set (Qubits n))) with hPU
  have hsub : qromInputs (m := m) (a := a) S ⊆ qromInputs (m := m) (a := a) Set.univ :=
    qromInputs_mono S Set.univ (Set.subset_univ _)
  have h1 : PU * PS = PS := basisProj_mul _ _ hsub
  have h2 : PS * PU = PS := basisProj_mul' _ _ hsub
  have hXU : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PU) * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PU) = X := by
    conv_lhs => rw [← hX]
    calc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PU) *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PS) * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PS)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PU)
        = (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PU) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PS)) * X *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PS) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PU)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, h2]
          exact hX
  have key := h k hk X hXU
  have hV : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ qromIdeal (a := a) d Set.univ) * X *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ qromIdeal (a := a) d Set.univ)ᴴ =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ qromIdeal d S) * X *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ qromIdeal d S)ᴴ := by
    have hVS := ideal_mul_proj (a := a) d S
    rw [← hVS]
    conv_lhs => rw [← hX]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, basisProj_adj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ qromIdeal (a := a) d Set.univ),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 2
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [← hV]
  exact key

lemma expTOn_mono {q : ℕ} (A : ACircuit q) (B B' : Set (Qubits q)) (h : B ⊆ B')
    (hne : ∃ ρ, IsDensityOn B ρ) : expTOn A B ≤ expTOn A B' := by
  unfold expTOn
  obtain ⟨K, hK⟩ := ec_bound {ConstOverheadCompile.Main.Supplement.tGate} A
  apply csSup_le_csSup
  · refine ⟨K, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hK ρ (fun i j => density_entry ρ hρ.1 i j)
  · obtain ⟨ρ, hρ⟩ := hne
    exact ⟨_, ρ, hρ, rfl⟩
  · apply Set.image_mono
    intro ρ hρ
    refine ⟨hρ.1, ?_⟩
    rw [← hρ.2, ← Matrix.mul_assoc, basisProj_mul B B' h]

lemma expTOn_empty {q : ℕ} (A : ACircuit q) (B : Set (Qubits q))
    (hne : ¬ ∃ ρ, IsDensityOn B ρ) : expTOn A B = 0 := by
  unfold expTOn
  have : {ρ | IsDensityOn B ρ} = ∅ := by
    ext ρ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => hne ⟨ρ, h⟩
  rw [this, Set.image_empty, Real.sSup_empty]

end Mono

end A8ST

open SparseTCount QAlgorithms A8ST in
/-- Corollary 5.2 (arXiv:2607.28260v2, p. 39), from Theorem 5.1 with `s = 2^n`. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ n m : ℕ, 2 ≤ n → 2 ≤ m → ∀ ε : ℝ, ε < 1 / 128 →
        ∃ d : DataVec n m,
          ∀ (a : ℕ) (A : ACircuit (n + m + a)), IsAdaptiveQROM A d Set.univ ε →
            c * min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) ≤
              expTOn A (qromInputs (m := m) (a := a) Set.univ) := by
  obtain ⟨c, hc, h51⟩ := theorem_5_1
  refine ⟨c, hc, fun n m hn hm ε hε => ?_⟩
  have hs4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨d, _, hA⟩ := h51 n m (2 ^ n) hm hs4 le_rfl ε hε
  refine ⟨d, fun a A hAq => ?_⟩
  have h1 := hA a A (qrom_mono A d _ ε hAq)
  push_cast at h1
  have hpos : 0 < c * min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) := by
    apply mul_pos hc
    apply lt_min
    · positivity
    · apply Real.sqrt_pos.mpr
      have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      positivity
  by_cases hne : ∃ ρ, IsDensityOn (qromInputs (m := m) (a := a) (↑(supp d) : Set (Qubits n))) ρ
  · exact le_trans h1 (expTOn_mono A _ _ (qromInputs_mono _ _ (Set.subset_univ _)) hne)
  · rw [expTOn_empty A _ hne] at h1
    linarith
