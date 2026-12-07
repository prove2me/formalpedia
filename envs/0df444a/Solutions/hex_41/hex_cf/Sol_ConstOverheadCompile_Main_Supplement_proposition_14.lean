-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.proposition_14
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T17:44:22.915932+00:00
-- url     : https://prove2.me/submissions/b5e0cf11-edfd-4c5b-8619-9b0e31478ee7

import Mathlib
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

open scoped Kronecker Matrix MatrixOrder ComplexOrder InnerProductSpace

-- ===== U


namespace P14
open QAlgorithms ConstOverheadCompile.Main

theorem t9s1_ofMatrix1_isUnitary {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    (Gate.ofMatrix1 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix1]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 1 ≃ Bool :=
    { toFun := fun b => b 0
      invFun := fun b _ => b
      left_inv := fun b => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

theorem t9s1_ofMatrix2_isUnitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    (Gate.ofMatrix2 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix2]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 2 ≃ Bool × Bool :=
    { toFun := fun b => (b 0, b 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun b => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => by simp }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

theorem t9s1_hadamard_mem_unitary : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change hadamard * hadamardᴴ = 1
  have hH : hadamardᴴ = hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hadamard, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hH, hadamard_mul_self]

theorem t9s1_gateT_mem_unitary : gateT ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change gateT * gateTᴴ = 1
  have hT : gateTᴴ = Matrix.diagonal (fun a => if a then star (Complex.exp (Complex.I * Real.pi / 4)) else 1) := by
    ext x y
    simp only [gateT, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hT, gateT, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      have harg : Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

theorem t9s1_cnot_mem_unitary : cnot ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cnot * cnotᴴ = 1
  have hC : cnotᴴ = cnot := by
    ext p q
    simp only [cnot, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hpq : p.1 = q.1 ∧ p.2 = xor q.2 q.1
    · have hqp : q.1 = p.1 ∧ q.2 = xor p.2 p.1 := by
        refine ⟨hpq.1.symm, ?_⟩
        rw [hpq.1, hpq.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_pos hpq, if_pos hqp, star_one]
    · have hqp : ¬ (q.1 = p.1 ∧ q.2 = xor p.2 p.1) := by
        intro h
        apply hpq
        refine ⟨h.1.symm, ?_⟩
        rw [h.1, h.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_neg hpq, if_neg hqp, star_zero]
  rw [hC]
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> norm_num

theorem t9s1_rot_mem_unitary (θ : ℝ) : rot θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rot θ * (rot θ)ᴴ = 1
  have hdiag : (rot θ)ᴴ = Matrix.diagonal (fun x => if x then star (Complex.exp ((θ : ℂ) * Complex.I)) else 1) := by
    ext x y
    simp only [rot, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hdiag, rot, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

theorem t9s1_cliffordT_isUnitary : ∀ g ∈ CliffordT, g.IsUnitary := by
  intro g hg
  rcases hg with rfl | rfl | rfl
  · exact t9s1_ofMatrix1_isUnitary t9s1_hadamard_mem_unitary
  · exact t9s1_ofMatrix1_isUnitary t9s1_gateT_mem_unitary
  · exact t9s1_ofMatrix2_isUnitary t9s1_cnot_mem_unitary
theorem t9s1_embedOp_mul {m n : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    have hsum : (∑ x : Qubits n,
        (if ∀ a : Fin n, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0)) =
        ∑ x : Qubits n,
          if ∀ a : Fin n, a ∉ Set.range w → y a = x a then
            A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun a ha =>
          (hyx a ha).symm.trans (hyz a ha)
        rw [if_pos hyx, if_pos hxz, if_pos hyx]
      · rw [if_neg hyx, zero_mul, if_neg hyx]
    rw [hsum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => x ∘ w)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨b, rfl⟩
          exact congrFun h b
        · exact (hx₁ a ha).symm.trans (hx₂ a ha))
      (fun x' _ => by
        refine ⟨fun a => if h : ∃ b : Fin m, w b = a then x' (Classical.choose h) else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have hnot : ¬ ∃ b : Fin m, w b = a := by simpa [Set.mem_range] using ha
          simp [hnot]
        · funext b
          have h : ∃ b' : Fin m, w b' = w b := ⟨b, rfl⟩
          simp only [Function.comp_apply, h, ↓reduceDIte]
          exact congrArg x' (w.injective (Classical.choose_spec h)))
      (fun _ _ => rfl)
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hxz : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun hxz =>
        hyz (fun a ha => (hyx a ha).trans (hxz a ha))
      rw [if_neg hxz, mul_zero]
    · rw [if_neg hyx, zero_mul]

theorem t9s1_embedOp_conjTranspose {m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp Mᴴ w = (embedOp M w)ᴴ := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range w → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range w → z a = y a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

theorem t9s1_embedOp_isUnitary {m n : ℕ} {M : Matrix (Qubits m) (Qubits m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits m) ℂ) (w : Fin m ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change M * Mᴴ = 1 at hM
  change embedOp M w * (embedOp M w)ᴴ = 1
  rw [← t9s1_embedOp_conjTranspose, ← t9s1_embedOp_mul, hM, embedOp_one]

end P14

-- ===== U2


namespace P14
open QAlgorithms ConstOverheadCompile.Main
lemma t9s1_unitary_mul_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

lemma t9s1_unitary_conjTranspose_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

lemma t9s1_unitary_conjTranspose_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact t9s1_unitary_conjTranspose_mul hU

lemma t9s1_trace_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, t9s1_unitary_conjTranspose_mul hU, one_mul]

lemma t9s1_hermitian_spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma t9s1_conj_diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) :
    U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hs_diag : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [Pi.star_apply, hs i]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Matrix.diagonal s * Uᴴ) * (U * ((Matrix.diagonal s)ᴴ * Uᴴ))
      = U * (Matrix.diagonal s * (Uᴴ * U) * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          rw [t9s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hs_diag, Matrix.mul_one]
    _ = 1 := t9s1_unitary_mul_conjTranspose hU

lemma t9s1_conj_diag_mul_conj_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d₁ d₂ : ι → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [t9s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

lemma t9s1_traceNorm_eq_sum_abs_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i : ι, |hX.eigenvalues i| := by
  have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have h2 : CFC.abs X = cfc (fun r : ℝ => ‖r‖) X :=
    CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)
  have h3 : cfc (fun r : ℝ => ‖r‖) X = hX.cfc (fun r : ℝ => ‖r‖) :=
    Matrix.IsHermitian.cfc_eq hX _
  have h4 : (hX.cfc (fun r : ℝ => ‖r‖)).trace = ∑ i : ι, ((|hX.eigenvalues i| : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [t9s1_trace_conj_unitary hX.eigenvectorUnitary.prop, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, h2, h3, h4, Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma t9s1_traceNorm_eq_trace_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ Matrix.unitaryGroup ι ℂ, WildeQIT.traceNorm X = (Matrix.trace (S * X)).re := by
  let s : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  have hS : U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    t9s1_conj_diag_unitary U hU s fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨U * Matrix.diagonal s * Uᴴ, hS, ?_⟩
  have hdiag : (fun i => s i * (hX.eigenvalues i : ℂ)) =
      (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) := by
    ext i
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hSX : (U * Matrix.diagonal s * Uᴴ) * X =
      U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [t9s1_hermitian_spectral hX]
    rw [t9s1_conj_diag_mul_conj_diag U hU s (fun i => (hX.eigenvalues i : ℂ)), hdiag]
  rw [hSX, t9s1_trace_conj_unitary hU, Matrix.trace_diagonal,
    t9s1_traceNorm_eq_sum_abs_eigenvalues hX, Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma t9s1_unitary_entry_norm_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have h1 : (Wᴴ * W) j j = 1 := by
    rw [t9s1_unitary_conjTranspose_mul hW, Matrix.one_apply_eq]
  have h2 : ∑ k : ι, ‖W k j‖ ^ 2 = 1 := by
    have h1' : (∑ k : ι, star (W k j) * W k j).re = (1 : ℂ).re := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg Complex.re h1
    simp only [Complex.one_re] at h1'
    rw [← h1', Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (W k j) * W k j = ((‖W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    calc ‖W i j‖ ^ 2 ≤ ∑ k : ι, ‖W k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := h2
  nlinarith [norm_nonneg (W i j)]

lemma t9s1_norm_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.trace (W * X)‖ ≤ WildeQIT.traceNorm X := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  let W' : Matrix ι ι ℂ := Uᴴ * W * U
  have hW' : W' ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem (t9s1_unitary_conjTranspose_mem hU) hW) hU
  have htr : Matrix.trace (W * X) =
      ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
    calc Matrix.trace (W * X)
        = Matrix.trace (W * (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ)) := by
            conv_lhs => rw [t9s1_hermitian_spectral hX]
      _ = Matrix.trace ((W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (W' * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            simp only [W', Matrix.mul_assoc]
      _ = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, t9s1_traceNorm_eq_sum_abs_eigenvalues hX]
  calc ‖∑ i : ι, W' i i * (hX.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖W' i i * (hX.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖W' i i‖ * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hX.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (t9s1_unitary_entry_norm_le_one hW' i i) (abs_nonneg _)
    _ = ∑ i : ι, |hX.eigenvalues i| := by simp

lemma t9s1_re_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (W * X)).re ≤ WildeQIT.traceNorm X :=
  (Complex.re_le_norm _).trans (t9s1_norm_trace_unitary_mul_le hX hW)
end P14

-- ===== B1


namespace P14
open QAlgorithms ConstOverheadCompile.Main
open Classical

section Rel
variable {N M : ℕ}

/-- canonical configuration pulled back from an actual configuration -/
def pull (π : Fin M → Option (Fin N)) (x : Qubits N) : Qubits M :=
  fun i => match π i with | some p => x p | none => false

def InRan (π : Fin M → Option (Fin N)) (p : Fin N) : Prop := ∃ i, π i = some p

def PInj (π : Fin M → Option (Fin N)) : Prop := ∀ i j p, π i = some p → π j = some p → i = j

noncomputable def Rel (π : Fin M → Option (Fin N)) (u : Qubits M → ℂ) (w : Qubits N → ℂ) : Prop :=
  ∀ x, w x = if (∀ p, ¬ InRan π p → x p = false) then u (pull π x) else 0

lemma pull_some {π : Fin M → Option (Fin N)} {i : Fin M} {p : Fin N} (h : π i = some p)
    (x : Qubits N) : pull π x i = x p := by
  simp [pull, h]

lemma pull_none {π : Fin M → Option (Fin N)} {i : Fin M} (h : π i = none)
    (x : Qubits N) : pull π x i = false := by
  simp [pull, h]

lemma proj_mulVec {K : ℕ} (q : Fin K) (b : Bool) (v : Qubits K → ℂ) :
    AdaptiveCircuit.proj q b *ᵥ v = fun x => if x q = b then v x else 0 := by
  funext x
  simp only [AdaptiveCircuit.proj, Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma rel_proj_mapped {π : Fin M → Option (Fin N)} {u w} (hR : Rel π u w) {i : Fin M} {p : Fin N}
    (h : π i = some p) (b : Bool) :
    Rel π (AdaptiveCircuit.proj i b *ᵥ u) (AdaptiveCircuit.proj p b *ᵥ w) := by
  intro x
  rw [proj_mulVec, proj_mulVec]
  simp only
  rw [hR x, pull_some h]
  split_ifs <;> simp_all

lemma rel_proj_unmapped {π : Fin M → Option (Fin N)} {u w} (hR : Rel π u w) {p : Fin N}
    (h : ¬ InRan π p) (b : Bool) :
    AdaptiveCircuit.proj p b *ᵥ w = if b = false then w else 0 := by
  rw [proj_mulVec]
  funext x
  by_cases hb : b = false
  · subst hb
    simp only [if_true]
    split_ifs with hx
    · rfl
    · rw [hR x, if_neg]
      intro hc
      exact hx (hc p h)
  · have hb' : b = true := by simpa using hb
    subst hb'
    simp only [Bool.true_eq_false, if_false, Pi.zero_apply]
    split_ifs with hx
    · rw [hR x, if_neg]
      intro hc
      rw [hc p h] at hx
      exact Bool.false_ne_true hx
    · rfl

lemma rel_extend {π : Fin M → Option (Fin N)} {u w} (hR : Rel π u w) {i : Fin M} {p : Fin N}
    (hi : π i = none) (hp : ¬ InRan π p) (hu : ∀ y, u y ≠ 0 → y i = false) :
    Rel (Function.update π i (some p)) u w := by
  intro x
  have hInRan : ∀ r, InRan (Function.update π i (some p)) r ↔ (InRan π r ∨ r = p) := by
    intro r
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; simp at hj; exact Or.inr hj.symm
      · rw [Function.update_of_ne hji] at hj; exact Or.inl ⟨j, hj⟩
    · rintro (⟨j, hj⟩ | rfl)
      · refine ⟨j, ?_⟩
        have hji : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj
        rw [Function.update_of_ne hji]; exact hj
      · exact ⟨i, by simp⟩
  by_cases hxp : x p = false
  · have hpull : pull (Function.update π i (some p)) x = pull π x := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [pull, hi, hxp]
      · simp [pull, Function.update_of_ne hji]
    rw [hpull, hR x]
    have hc : (∀ r, ¬ InRan π r → x r = false) ↔
        (∀ r, ¬ InRan (Function.update π i (some p)) r → x r = false) := by
      constructor
      · intro h r hr
        rw [hInRan] at hr
        exact h r (fun h' => hr (Or.inl h'))
      · intro h r hr
        by_cases hrp : r = p
        · subst hrp; exact hxp
        · exact h r (by rw [hInRan]; rintro (h1 | h1) <;> contradiction)
    by_cases h1 : (∀ r, ¬ InRan π r → x r = false)
    · rw [if_pos h1, if_pos (hc.1 h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hc.2 h2))]
  · have hxp' : x p = true := by simpa using hxp
    rw [hR x, if_neg (fun h => hxp (h p hp))]
    split_ifs with h2
    · symm
      by_contra hne
      have := hu _ hne
      simp [pull, hxp'] at this
    · rfl

/-- action of an embedded gate on a vector -/
lemma embedOp_mulVec {k K : ℕ} (Mt : Matrix (Qubits k) (Qubits k) ℂ) (ω : Fin k ↪ Fin K)
    (v : Qubits K → ℂ) (x : Qubits K) :
    (embedOp Mt ω *ᵥ v) x = ∑ s : Qubits k, Mt (x ∘ ω) s * v (Function.extend ω s x) := by
  simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply]
  have hL : (∑ z : Qubits K, (if ∀ a : Fin K, a ∉ Set.range ω → x a = z a then
      Mt (x ∘ ω) (z ∘ ω) else 0) * v z) =
      ∑ z ∈ Finset.univ.filter (fun z : Qubits K => ∀ a : Fin K, a ∉ Set.range ω → x a = z a),
        Mt (x ∘ ω) (z ∘ ω) * v z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [hL]
  have hext : ∀ s : Qubits k, (Function.extend ω s x) ∘ ω = s := by
    intro s; funext t; simp [ω.injective.extend_apply]
  refine Finset.sum_bij' (fun z _ => z ∘ ω) (fun s _ => Function.extend ω s x)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    rw [Function.extend_apply']
    rintro ⟨t, rfl⟩; exact ha ⟨t, rfl⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext a
    by_cases ha : ∃ t, ω t = a
    · obtain ⟨t, rfl⟩ := ha
      simp [ω.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ ha]
      exact hz a (by rintro ⟨t, ht⟩; exact ha ⟨t, ht⟩)
  · intro s _; exact hext s
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have : Function.extend ω (z ∘ ω) x = z := by
      funext a
      by_cases ha : ∃ t, ω t = a
      · obtain ⟨t, rfl⟩ := ha
        simp [ω.injective.extend_apply]
      · rw [Function.extend_apply' _ _ _ ha]
        exact hz a (by rintro ⟨t, ht⟩; exact ha ⟨t, ht⟩)
    rw [this]

lemma rel_gate {π : Fin M → Option (Fin N)} {u w} (hR : Rel π u w) (hinj : PInj π) {k : ℕ}
    (Mt : Matrix (Qubits k) (Qubits k) ℂ) (ω : Fin k ↪ Fin N) (ω' : Fin k ↪ Fin M)
    (hω : ∀ t, π (ω' t) = some (ω t)) :
    Rel π (embedOp Mt ω' *ᵥ u) (embedOp Mt ω *ᵥ w) := by
  intro x
  rw [embedOp_mulVec]
  have hcomp : x ∘ ω = pull π x ∘ ω' := by
    funext t; simp [pull_some (hω t)]
  have hcond : ∀ s : Qubits k, (∀ p, ¬ InRan π p → Function.extend ω s x p = false) ↔
      (∀ p, ¬ InRan π p → x p = false) := by
    intro s
    have hp : ∀ p, ¬ InRan π p → Function.extend ω s x p = x p := by
      intro p hp
      rw [Function.extend_apply']
      rintro ⟨t, rfl⟩; exact hp ⟨ω' t, hω t⟩
    exact ⟨fun h p hq => (hp p hq) ▸ h p hq, fun h p hq => (hp p hq).symm ▸ h p hq⟩
  have hpull : ∀ s : Qubits k, pull π (Function.extend ω s x) = Function.extend ω' s (pull π x) := by
    intro s
    funext i
    rcases hπ : π i with _ | p
    · rw [pull_none hπ, Function.extend_apply', pull_none hπ]
      rintro ⟨t, rfl⟩; rw [hω t] at hπ; cases hπ
    · rw [pull_some hπ]
      by_cases hpt : ∃ t, ω t = p
      · obtain ⟨t, rfl⟩ := hpt
        have : i = ω' t := hinj _ _ _ hπ (hω t)
        subst this
        simp [ω.injective.extend_apply, ω'.injective.extend_apply]
      · rw [Function.extend_apply' _ _ _ hpt, Function.extend_apply', pull_some hπ]
        rintro ⟨t, rfl⟩; rw [hω t] at hπ; exact hpt ⟨t, (Option.some.inj hπ)⟩
  by_cases hc : ∀ p, ¬ InRan π p → x p = false
  · rw [if_pos hc, embedOp_mulVec, ← hcomp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hR, if_pos ((hcond s).2 hc), hpull]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hR, if_neg (fun h => hc ((hcond s).1 h)), mul_zero]

/-! support lemmas on the canonical side -/

lemma supp_proj {u : Qubits M → ℂ} {i : Fin M} {c : Bool} (hu : ∀ y, u y ≠ 0 → y i = c) (b : Bool) :
    AdaptiveCircuit.proj i b *ᵥ u = if b = c then u else 0 := by
  rw [proj_mulVec]
  funext y
  by_cases hb : b = c
  · subst hb; simp only [if_true]
    split_ifs with h
    · rfl
    · by_contra hne; exact h (hu y (Ne.symm hne))
  · simp only [hb, if_false, Pi.zero_apply]
    split_ifs with h
    · by_contra hne; exact hb (h ▸ hu y hne)
    · rfl

lemma supp_gate {u : Qubits M → ℂ} {i : Fin M} {c : Bool} (hu : ∀ y, u y ≠ 0 → y i = c) {k : ℕ}
    (Mt : Matrix (Qubits k) (Qubits k) ℂ) (ω : Fin k ↪ Fin M) (hi : i ∉ Set.range ω) :
    ∀ y, (embedOp Mt ω *ᵥ u) y ≠ 0 → y i = c := by
  intro y hy
  by_contra hne
  apply hy
  rw [embedOp_mulVec]
  refine Finset.sum_eq_zero fun s _ => ?_
  have : u (Function.extend ω s y) = 0 := by
    by_contra h
    have := hu _ h
    rw [Function.extend_apply' _ _ _ (by rintro ⟨t, rfl⟩; exact hi ⟨t, rfl⟩)] at this
    exact hne this
  rw [this, mul_zero]

lemma supp_proj_other {u : Qubits M → ℂ} {i : Fin M} {c : Bool} (hu : ∀ y, u y ≠ 0 → y i = c)
    (q : Fin M) (b : Bool) : ∀ y, (AdaptiveCircuit.proj q b *ᵥ u) y ≠ 0 → y i = c := by
  intro y hy
  rw [proj_mulVec] at hy
  simp only at hy
  split_ifs at hy
  · exact hu y hy
  · exact absurd rfl hy

lemma supp_proj_self (u : Qubits M → ℂ) (q : Fin M) (b : Bool) :
    ∀ y, (AdaptiveCircuit.proj q b *ᵥ u) y ≠ 0 → y q = b := by
  intro y hy
  rw [proj_mulVec] at hy
  simp only at hy
  split_ifs at hy with h
  · exact h
  · exact absurd rfl hy

end Rel
end P14

-- ===== B2


namespace P14
open QAlgorithms ConstOverheadCompile.Main
open Classical

lemma my_castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma my_natAdd_inj {n m : ℕ} {i j : Fin m} (h : Fin.natAdd n i = Fin.natAdd n j) : i = j := by
  apply Fin.ext; have := congrArg Fin.val h; simpa using this

section Split
variable {n m a : ℕ}

def piOf (σ : Fin m → Option (Fin a)) : Fin (n + m) → Option (Fin (n + a)) :=
  Fin.append (fun i : Fin n => some (Fin.castAdd a i)) (fun i => (σ i).map (Fin.natAdd n))

lemma piOf_castAdd (σ : Fin m → Option (Fin a)) (i : Fin n) :
    piOf (n := n) σ (Fin.castAdd m i) = some (Fin.castAdd a i) := by
  simp [piOf]

lemma piOf_natAdd (σ : Fin m → Option (Fin a)) (i : Fin m) :
    piOf (n := n) σ (Fin.natAdd n i) = (σ i).map (Fin.natAdd n) := by
  simp [piOf]

lemma pull_piOf_append (σ : Fin m → Option (Fin a)) (x : Qubits n) (j : Qubits a) :
    pull (piOf σ) (Fin.append x j) = Fin.append x (pull σ j) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [pull_some (piOf_castAdd σ i)]; simp
  · rw [Fin.append_right]
    rcases h : σ i with _ | q
    · rw [pull_none (by rw [piOf_natAdd, h]; rfl), pull_none h]
    · rw [pull_some (by rw [piOf_natAdd, h]; rfl), pull_some h, Fin.append_right]

lemma inRan_piOf_castAdd (σ : Fin m → Option (Fin a)) (d : Fin n) :
    InRan (piOf (n := n) σ) (Fin.castAdd a d) := ⟨_, piOf_castAdd σ d⟩

lemma inRan_piOf_natAdd (σ : Fin m → Option (Fin a)) (q : Fin a) :
    InRan (piOf (n := n) σ) (Fin.natAdd n q) ↔ InRan σ q := by
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro hi; rw [piOf_castAdd] at hi
      exact absurd (Option.some.inj hi) (my_castAdd_ne_natAdd _ _)
    · intro hi; rw [piOf_natAdd] at hi
      rcases h : σ i with _ | q'
      · rw [h] at hi; cases hi
      · rw [h] at hi
        have := my_natAdd_inj (Option.some.inj hi)  -- may fail
        exact ⟨i, by rw [h, this]⟩
  · rintro ⟨i, hi⟩
    exact ⟨Fin.natAdd n i, by rw [piOf_natAdd, hi]; rfl⟩

lemma pinj_piOf {σ : Fin m → Option (Fin a)} (h : PInj σ) : PInj (piOf (n := n) σ) := by
  intro i j p hi hj
  revert hi hj
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hi hj
  · rw [piOf_castAdd] at hi hj
    rw [← hj] at hi
    have := Option.some.inj hi
    rw [Fin.castAdd_inj.mp this]
  · rw [piOf_castAdd] at hi; rw [piOf_natAdd, ← hi] at hj
    rcases h' : σ j with _ | q
    · rw [h'] at hj; cases hj
    · rw [h'] at hj; exact absurd (Option.some.inj hj).symm (my_castAdd_ne_natAdd _ _)
  · rw [piOf_castAdd] at hj; rw [piOf_natAdd, ← hj] at hi
    rcases h' : σ i with _ | q
    · rw [h'] at hi; cases hi
    · rw [h'] at hi; exact absurd (Option.some.inj hi).symm (my_castAdd_ne_natAdd _ _)
  · rw [piOf_natAdd] at hi hj
    rcases h1 : σ i with _ | q1 <;> rcases h2 : σ j with _ | q2 <;> rw [h1] at hi <;> rw [h2] at hj
    · cases hi
    · cases hi
    · cases hj
    · rw [← hj] at hi
      have := my_natAdd_inj (Option.some.inj hi)
      subst this
      rw [h i j q1 h1 h2]

lemma piOf_update (σ : Fin m → Option (Fin a)) (i : Fin m) (q : Fin a) :
    piOf (n := n) (Function.update σ i (some q)) =
      Function.update (piOf σ) (Fin.natAdd n i) (some (Fin.natAdd n q)) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [piOf_castAdd, Function.update_of_ne (my_castAdd_ne_natAdd _ _), piOf_castAdd]
  · rw [piOf_natAdd]
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne, piOf_natAdd]
      intro h; exact hj (my_natAdd_inj h)

/-- squared norm of a vector -/
noncomputable def nsq {K : ℕ} (v : Qubits K → ℂ) : ℝ := ∑ z, ‖v z‖ ^ 2

/-- overlap of the data part with ψ, for ancilla string j -/
noncomputable def amp (ψ : Qubits n → ℂ) (v : Qubits (n + a) → ℂ) (j : Qubits a) : ℂ :=
  ∑ x, star (ψ x) * v (Fin.append x j)

/-- fidelity-type quantity `⟨v| (ψψ† ⊗ I) |v⟩` -/
noncomputable def hfid (ψ : Qubits n → ℂ) (v : Qubits (n + a) → ℂ) : ℝ :=
  ∑ j, ‖amp ψ v j‖ ^ 2

lemma nsq_split (v : Qubits (n + a) → ℂ) :
    nsq v = ∑ j : Qubits a, ∑ x : Qubits n, ‖v (Fin.append x j)‖ ^ 2 := by
  unfold nsq
  rw [← (Fin.appendEquiv n a).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma transfer (σ : Fin m → Option (Fin a)) (hσ : PInj σ) {u : Qubits (n + m) → ℂ}
    {w : Qubits (n + a) → ℂ} (hR : Rel (piOf σ) u w)
    (hu : ∀ i, σ i = none → ∀ y, u y ≠ 0 → y (Fin.natAdd n i) = false)
    (Φ : (Qubits n → ℂ) → ℝ) (hΦ : Φ 0 = 0) :
    ∑ j : Qubits a, Φ (fun x => w (Fin.append x j)) =
      ∑ y : Qubits m, Φ (fun x => u (Fin.append x y)) := by
  let condA : Qubits a → Prop := fun j => ∀ q, ¬ InRan σ q → j q = false
  have hslice : ∀ j, (fun x => w (Fin.append x j)) =
      if condA j then (fun x => u (Fin.append x (pull σ j))) else 0 := by
    intro j
    funext x
    rw [hR, pull_piOf_append]
    have hc : (∀ p, ¬ InRan (piOf σ) p → Fin.append x j p = false) ↔ condA j := by
      constructor
      · intro h q hq
        have := h (Fin.natAdd n q) (by rwa [inRan_piOf_natAdd])
        simpa using this
      · intro h p hp
        revert hp
        refine Fin.addCases (fun d => ?_) (fun q => ?_) p
        · intro hp; exact absurd (inRan_piOf_castAdd σ d) hp
        · intro hp; rw [inRan_piOf_natAdd] at hp; simpa using h q hp
    by_cases h : condA j
    · rw [if_pos (hc.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]; rfl
  refine Finset.sum_bij_ne_zero (fun j _ _ => pull σ j) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j1 _ h1 j2 _ h2 heq
    have c1 : condA j1 := by
      by_contra hc; apply h1; rw [hslice, if_neg hc]; exact hΦ
    have c2 : condA j2 := by
      by_contra hc; apply h2; rw [hslice, if_neg hc]; exact hΦ
    funext q
    by_cases hq : InRan σ q
    · obtain ⟨i, hi⟩ := hq
      have := congrFun heq i
      rwa [pull_some hi, pull_some hi] at this
    · rw [c1 q hq, c2 q hq]
  · intro y _ hy
    have hne : (fun x => u (Fin.append x y)) ≠ 0 := by
      intro h; apply hy; rw [h]; exact hΦ
    obtain ⟨x0, hx0⟩ : ∃ x0, u (Fin.append x0 y) ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hyfalse : ∀ i, σ i = none → y i = false := by
      intro i hi
      have := hu i hi _ hx0
      simpa using this
    let j : Qubits a := fun q => if h : InRan σ q then y (Classical.choose h) else false
    have hcj : condA j := by
      intro q hq; simp [j, hq]
    have hpj : pull σ j = y := by
      funext i
      rcases hi : σ i with _ | q
      · rw [pull_none hi, hyfalse i hi]
      · rw [pull_some hi]
        have hq : InRan σ q := ⟨i, hi⟩
        simp only [j, hq, dite_true]
        rw [hσ _ _ _ (Classical.choose_spec hq) hi]
    refine ⟨j, Finset.mem_univ _, ?_, hpj⟩
    rw [hslice, if_pos hcj, hpj]; exact hy
  · intro j _ hj
    have c1 : condA j := by
      by_contra hc; apply hj; rw [hslice, if_neg hc]; exact hΦ
    rw [hslice, if_pos c1]

lemma nsq_transfer (σ : Fin m → Option (Fin a)) (hσ : PInj σ) {u : Qubits (n + m) → ℂ}
    {w : Qubits (n + a) → ℂ} (hR : Rel (piOf σ) u w)
    (hu : ∀ i, σ i = none → ∀ y, u y ≠ 0 → y (Fin.natAdd n i) = false) :
    nsq w = nsq u := by
  rw [nsq_split, nsq_split]
  exact transfer σ hσ hR hu (fun v => ∑ x, ‖v x‖ ^ 2) (by simp)

lemma hfid_transfer (ψ : Qubits n → ℂ) (σ : Fin m → Option (Fin a)) (hσ : PInj σ)
    {u : Qubits (n + m) → ℂ}
    {w : Qubits (n + a) → ℂ} (hR : Rel (piOf σ) u w)
    (hu : ∀ i, σ i = none → ∀ y, u y ≠ 0 → y (Fin.natAdd n i) = false) :
    hfid ψ w = hfid ψ u := by
  unfold hfid amp
  exact transfer σ hσ hR hu (fun v => ‖∑ x, star (ψ x) * v x‖ ^ 2) (by simp)

end Split
end P14

-- ===== B3


namespace P14
open QAlgorithms ConstOverheadCompile.Main
open Classical

lemma normsq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.star_def, Complex.conj_mul']; norm_cast

lemma nsq_eq_re {K : ℕ} (v : Qubits K → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  unfold nsq dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [normsq_eq_re]; rfl

lemma nsq_nonneg {K : ℕ} (v : Qubits K → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_zero {K : ℕ} : nsq (0 : Qubits K → ℂ) = 0 := by simp [nsq]

lemma nsq_pos_iff {K : ℕ} (v : Qubits K → ℂ) : 0 < nsq v ↔ v ≠ 0 := by
  constructor
  · intro h hv; rw [hv, nsq_zero] at h; exact lt_irrefl _ h
  · intro hv
    obtain ⟨z, hz⟩ : ∃ z, v z ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    unfold nsq
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun z => ‖v z‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ z))

lemma nsq_unitary {K : ℕ} {U : Matrix (Qubits K) (Qubits K) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Qubits K) ℂ) (v : Qubits K → ℂ) :
    nsq (U *ᵥ v) = nsq v := by
  rw [nsq_eq_re, nsq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, Matrix.one_mulVec]

lemma nsq_proj_add {K : ℕ} (q : Fin K) (v : Qubits K → ℂ) :
    nsq (AdaptiveCircuit.proj q false *ᵥ v) + nsq (AdaptiveCircuit.proj q true *ᵥ v) = nsq v := by
  rw [proj_mulVec, proj_mulVec]
  unfold nsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases hx : x q with _ | _ <;> simp [hx]

lemma cliffordT_embed_unitary {K : ℕ} (g : GateApp CliffordT K) :
    embedOp g.gate.mat g.wires ∈ Matrix.unitaryGroup (Qubits K) ℂ :=
  t9s1_embedOp_isUnitary (t9s1_cliffordT_isUnitary g.gate g.mem) g.wires

/-- Cauchy–Schwarz for complex finite sums -/
lemma cs_sum {ι : Type} [Fintype ι] (f g : ι → ℂ) :
    ‖∑ i, f i * g i‖ ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) * (∑ i, ‖g i‖ ^ 2) := by
  have h1 : ‖∑ i, f i * g i‖ ≤ ∑ i, ‖f i‖ * ‖g i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  calc ‖∑ i, f i * g i‖ ^ 2 ≤ (∑ i, ‖f i‖ * ‖g i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

section Fid
variable {n a : ℕ}

lemma hfid_nonneg (ψ : Qubits n → ℂ) (v : Qubits (n + a) → ℂ) : 0 ≤ hfid ψ v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hfid_le_nsq (ψ : Qubits n → ℂ) (hψ : nsq ψ = 1) (v : Qubits (n + a) → ℂ) :
    hfid ψ v ≤ nsq v := by
  rw [nsq_split]
  unfold hfid amp
  refine Finset.sum_le_sum fun j _ => ?_
  have := cs_sum (fun x => star (ψ x)) (fun x => v (Fin.append x j))
  simp only [norm_star] at this
  unfold nsq at hψ
  rw [hψ, one_mul] at this
  exact this

lemma hfid_zero (ψ : Qubits n → ℂ) : hfid ψ (0 : Qubits (n + a) → ℂ) = 0 := by
  simp [hfid, amp]

end Fid

section Funct
variable {S : Set Gate} {K : ℕ}

/-- sum over the branches of a function of the branch vectors -/
noncomputable def Ls (h : (Qubits K → ℂ) → ℝ) (A : AdaptiveCircuit S K) (w : Qubits K → ℂ) : ℝ :=
  ((AdaptiveCircuit.krausList A).map fun Kr => h (Kr *ᵥ w)).sum

lemma Ls_done (h : (Qubits K → ℂ) → ℝ) (w : Qubits K → ℂ) :
    Ls h (AdaptiveCircuit.done : AdaptiveCircuit S K) w = h w := by
  simp [Ls, AdaptiveCircuit.krausList]

lemma Ls_gate (h : (Qubits K → ℂ) → ℝ) (g : GateApp S K) (k : AdaptiveCircuit S K)
    (w : Qubits K → ℂ) :
    Ls h (AdaptiveCircuit.gate g k) w = Ls h k (embedOp g.gate.mat g.wires *ᵥ w) := by
  simp only [Ls, AdaptiveCircuit.krausList, List.map_map]
  congr 1
  refine List.map_congr_left fun Kr _ => ?_
  simp [Matrix.mulVec_mulVec]

lemma Ls_measure (h : (Qubits K → ℂ) → ℝ) (q : Fin K) (k : Bool → AdaptiveCircuit S K)
    (w : Qubits K → ℂ) :
    Ls h (AdaptiveCircuit.measure q k) w =
      Ls h (k false) (AdaptiveCircuit.proj q false *ᵥ w) +
        Ls h (k true) (AdaptiveCircuit.proj q true *ᵥ w) := by
  simp only [Ls, AdaptiveCircuit.krausList, List.map_append, List.map_map, List.sum_append]
  congr 1 <;> congr 1 <;> refine List.map_congr_left fun Kr _ => ?_ <;>
    simp [Matrix.mulVec_mulVec]

lemma Ls_zero (h : (Qubits K → ℂ) → ℝ) (h0 : h 0 = 0) (A : AdaptiveCircuit S K) :
    Ls h A 0 = 0 := by
  simp [Ls, h0]

lemma Ls_nonneg (h : (Qubits K → ℂ) → ℝ) (h0 : ∀ v, 0 ≤ h v) (A : AdaptiveCircuit S K)
    (w : Qubits K → ℂ) : 0 ≤ Ls h A w := by
  unfold Ls
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact h0 _

lemma Ls_mono (h h' : (Qubits K → ℂ) → ℝ) (hh : ∀ v, h v ≤ h' v) (A : AdaptiveCircuit S K)
    (w : Qubits K → ℂ) : Ls h A w ≤ Ls h' A w := by
  unfold Ls
  induction (AdaptiveCircuit.krausList A) with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (hh _) ih

lemma Ls_sub (h h' : (Qubits K → ℂ) → ℝ) (A : AdaptiveCircuit S K) (w : Qubits K → ℂ) :
    Ls (fun v => h v - h' v) A w = Ls h A w - Ls h' A w := by
  unfold Ls
  induction (AdaptiveCircuit.krausList A) with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

lemma Ls_nsq_le (A : AdaptiveCircuit CliffordT K) (w : Qubits K → ℂ) :
    Ls nsq A w ≤ nsq w := by
  induction A generalizing w with
  | done => rw [Ls_done]
  | gate g k ih =>
      rw [Ls_gate]
      exact (ih _).trans (le_of_eq (nsq_unitary (cliffordT_embed_unitary g) w))
  | measure q k ih =>
      rw [Ls_measure, ← nsq_proj_add q w]
      exact add_le_add (ih _ _) (ih _ _)

/-- Born-weighted gate count, vector form -/
noncomputable def Es : AdaptiveCircuit S K → (Qubits K → ℂ) → ℝ
  | .done, _ => 0
  | .gate g k, w => nsq w + Es k (embedOp g.gate.mat g.wires *ᵥ w)
  | .measure q k, w => Es (k false) (AdaptiveCircuit.proj q false *ᵥ w) +
      Es (k true) (AdaptiveCircuit.proj q true *ᵥ w)

lemma Es_nonneg (A : AdaptiveCircuit S K) (w : Qubits K → ℂ) : 0 ≤ Es A w := by
  induction A generalizing w with
  | done => simp [Es]
  | gate g k ih => simp only [Es]; exact add_nonneg (nsq_nonneg _) (ih _)
  | measure q k ih => simp only [Es]; exact add_nonneg (ih _ _) (ih _ _)

lemma Es_zero (A : AdaptiveCircuit S K) : Es A 0 = 0 := by
  induction A with
  | done => simp [Es]
  | gate g k ih => simp [Es, ih, nsq_zero]
  | measure q k ih => simp [Es, ih]

lemma expectedCount_eq_Es (A : AdaptiveCircuit S K) (w : Qubits K → ℂ) :
    A.expectedCountIn Set.univ (Matrix.vecMulVec w (star w)) = Es A w := by
  induction A generalizing w with
  | done => simp [AdaptiveCircuit.expectedCountIn, Es]
  | gate g k ih =>
      simp only [AdaptiveCircuit.expectedCountIn, Es, Set.mem_univ, if_true]
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, ih,
        Matrix.trace_vecMulVec, nsq_eq_re]
      congr 1
      rw [dotProduct_comm]
  | measure q k ih =>
      simp only [AdaptiveCircuit.expectedCountIn, Es]
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, ih,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, ih]

end Funct
end P14

-- ===== B4


namespace P14
open QAlgorithms ConstOverheadCompile.Main
open Classical

abbrev COp (K : ℕ) := Fin 5 × Fin K × Fin K × Bool

def emb1 {K : ℕ} (i : Fin K) : Fin 1 ↪ Fin K := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

def emb2 {K : ℕ} (i j : Fin K) (h : i ≠ j) : Fin 2 ↪ Fin K :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

noncomputable def opMat {K : ℕ} (o : COp K) : Matrix (Qubits K) (Qubits K) ℂ :=
  if o.1 = 1 then embedOp (Gate.ofMatrix1 hadamard).mat (emb1 o.2.1)
  else if o.1 = 2 then embedOp (Gate.ofMatrix1 gateT).mat (emb1 o.2.1)
  else if o.1 = 3 then
    (if h : o.2.1 ≠ o.2.2.1 then embedOp (Gate.ofMatrix2 cnot).mat (emb2 o.2.1 o.2.2.1 h) else 1)
  else if o.1 = 4 then AdaptiveCircuit.proj o.2.1 o.2.2.2
  else 1

def e0 (K : ℕ) : Qubits K → ℂ := fun x => if x = (fun _ => false) then 1 else 0

noncomputable def run {K : ℕ} : List (COp K) → Qubits K → ℂ
  | [] => e0 K
  | o :: l => opMat o *ᵥ run l

lemma run_cons {K : ℕ} (o : COp K) (l : List (COp K)) : run (o :: l) = opMat o *ᵥ run l := rfl

lemma opMat_proj {K : ℕ} (i : Fin K) (b : Bool) : opMat ((4, i, i, b) : COp K) =
    AdaptiveCircuit.proj i b := by
  simp [opMat]

lemma opMat_nop {K : ℕ} (i : Fin K) : opMat ((0, i, i, false) : COp K) = 1 := by
  simp [opMat]

lemma gate_op {K : ℕ} (gt : Gate) (hg : gt ∈ CliffordT) (ω' : Fin gt.arity ↪ Fin K) :
    ∃ o : COp K, opMat o = embedOp gt.mat ω' := by
  rcases hg with rfl | rfl | rfl
  · refine ⟨(1, ω' ⟨0, by simp [Gate.ofMatrix1]⟩, ω' ⟨0, by simp [Gate.ofMatrix1]⟩, false), ?_⟩
    simp only [opMat, if_true]
    congr 1
    ext t
    have : t = ⟨0, by simp [Gate.ofMatrix1]⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst this; rfl
  · refine ⟨(2, ω' ⟨0, by simp [Gate.ofMatrix1]⟩, ω' ⟨0, by simp [Gate.ofMatrix1]⟩, false), ?_⟩
    simp only [opMat]
    simp only [show ((2 : Fin 5) = 1) = False by decide, show ((2 : Fin 5) = 2) = True by decide,
      if_true, if_false]
    congr 1
    ext t
    have : t = ⟨0, by simp [Gate.ofMatrix1]⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst this; rfl
  · have hne : ω' ⟨0, by simp [Gate.ofMatrix2]⟩ ≠ ω' ⟨1, by simp [Gate.ofMatrix2]⟩ := by
      intro h; exact absurd (congrArg Fin.val (ω'.injective h)) (by norm_num)
    refine ⟨(3, ω' ⟨0, by simp [Gate.ofMatrix2]⟩, ω' ⟨1, by simp [Gate.ofMatrix2]⟩, false), ?_⟩
    simp only [opMat]
    simp only [show ((3 : Fin 5) = 1) = False by decide, show ((3 : Fin 5) = 2) = False by decide,
      show ((3 : Fin 5) = 3) = True by decide, if_true, if_false]
    rw [dif_pos hne]
    congr 1
    ext t
    change Fin 2 at t
    fin_cases t <;> rfl

lemma cliffordT_arity (gt : Gate) (hg : gt ∈ CliffordT) : gt.arity ≤ 2 := by
  rcases hg with rfl | rfl | rfl <;> simp [Gate.ofMatrix1, Gate.ofMatrix2]

section Sim
variable {n a G : ℕ}

def Core (σ : Fin (2 * G) → Option (Fin a)) (u : Qubits (n + 2 * G) → ℂ)
    (w : Qubits (n + a) → ℂ) : Prop :=
  PInj σ ∧ Rel (piOf σ) u w ∧ (∀ i, σ i = none → ∀ y, u y ≠ 0 → y (Fin.natAdd n i) = false)

noncomputable def mcount (σ : Fin (2 * G) → Option (Fin a)) : ℕ :=
  (Finset.univ.filter (fun i => σ i ≠ none)).card

def Mono (σ σ' : Fin (2 * G) → Option (Fin a)) : Prop := ∀ i q, σ i = some q → σ' i = some q

lemma inRan_mono {σ σ' : Fin (2 * G) → Option (Fin a)} (h : Mono σ σ') {p : Fin (n + a)}
    (hp : InRan (piOf (n := n) σ) p) : InRan (piOf (n := n) σ') p := by
  revert hp
  refine Fin.addCases (fun d => ?_) (fun q => ?_) p
  · intro _; exact inRan_piOf_castAdd σ' d
  · intro hp
    rw [inRan_piOf_natAdd] at hp ⊢
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, h i q hi⟩

lemma ensure1 {σ : Fin (2 * G) → Option (Fin a)} {u : Qubits (n + 2 * G) → ℂ}
    {w : Qubits (n + a) → ℂ} (hC : Core σ u w) (hcnt : mcount σ < 2 * G) (p : Fin (n + a)) :
    ∃ σ', Mono σ σ' ∧ Core σ' u w ∧ InRan (piOf (n := n) σ') p ∧ mcount σ' ≤ mcount σ + 1 ∧
      (∀ i, σ' i = none → σ i = none) := by
  by_cases hp : InRan (piOf (n := n) σ) p
  · exact ⟨σ, fun _ _ h => h, hC, hp, by omega, fun _ h => h⟩
  · obtain ⟨hinj, hR, hsup⟩ := hC
    revert hp
    refine Fin.addCases (fun d => ?_) (fun q => ?_) p
    · intro hp; exact absurd (inRan_piOf_castAdd σ d) hp
    · intro hp
      rw [inRan_piOf_natAdd] at hp
      obtain ⟨i, hi⟩ : ∃ i, σ i = none := by
        by_contra h
        push Not at h
        have : Finset.univ.filter (fun i => σ i ≠ none) = Finset.univ :=
          Finset.filter_true_of_mem fun i _ => h i
        unfold mcount at hcnt
        rw [this, Finset.card_univ, Fintype.card_fin] at hcnt
        exact lt_irrefl _ hcnt
      refine ⟨Function.update σ i (some q), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j q' hj
        have : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj
        rw [Function.update_of_ne this]; exact hj
      · intro j k r hj hk
        by_cases hji : j = i <;> by_cases hki : k = i
        · rw [hji, hki]
        · subst hji
          rw [Function.update_of_ne hki] at hk; simp at hj; subst hj
          exact absurd ⟨k, hk⟩ hp
        · subst hki
          rw [Function.update_of_ne hji] at hj; simp at hk; subst hk
          exact absurd ⟨j, hj⟩ hp
        · rw [Function.update_of_ne hji] at hj; rw [Function.update_of_ne hki] at hk
          exact hinj j k r hj hk
      · rw [piOf_update]
        refine rel_extend hR (by rw [piOf_natAdd, hi]; rfl) ?_ (hsup i hi)
        rwa [inRan_piOf_natAdd]
      · intro j hj y hy
        have : j ≠ i := by rintro rfl; simp at hj
        rw [Function.update_of_ne this] at hj
        exact hsup j hj y hy
      · rw [inRan_piOf_natAdd]; exact ⟨i, by simp⟩
      · unfold mcount
        calc (Finset.univ.filter (fun j => Function.update σ i (some q) j ≠ none)).card
            ≤ (insert i (Finset.univ.filter (fun j => σ j ≠ none))).card := by
              apply Finset.card_le_card
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
              by_cases hji : j = i
              · exact Or.inl hji
              · rw [Function.update_of_ne hji] at hj; exact Or.inr hj
          _ ≤ _ := Finset.card_insert_le _ _
      · intro j hj
        have : j ≠ i := by rintro rfl; simp at hj
        rwa [Function.update_of_ne this] at hj

lemma ensureList {u : Qubits (n + 2 * G) → ℂ} {w : Qubits (n + a) → ℂ} (ps : List (Fin (n + a))) :
    ∀ {σ : Fin (2 * G) → Option (Fin a)}, Core σ u w → mcount σ + ps.length ≤ 2 * G →
    ∃ σ', Mono σ σ' ∧ Core σ' u w ∧ (∀ p ∈ ps, InRan (piOf (n := n) σ') p) ∧
      mcount σ' ≤ mcount σ + ps.length ∧ (∀ i, σ' i = none → σ i = none) := by
  induction ps with
  | nil => intro σ hC _; exact ⟨σ, fun _ _ h => h, hC, by simp, by simp, fun _ h => h⟩
  | cons p ps ih =>
      intro σ hC hcnt
      simp only [List.length_cons] at hcnt
      obtain ⟨σ1, hm1, hC1, hp1, hc1, hn1⟩ := ensure1 hC (by omega) p
      obtain ⟨σ2, hm2, hC2, hp2, hc2, hn2⟩ := ih hC1 (by omega)
      refine ⟨σ2, fun i q h => hm2 i q (hm1 i q h), hC2, ?_, ?_, fun i h => hn1 i (hn2 i h)⟩
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact inRan_mono hm2 hp1
        · exact hp2 r hr
      · simp only [List.length_cons]; omega

structure Inv (w : Qubits (n + a) → ℂ) (g0 : ℕ) (σ : Fin (2 * G) → Option (Fin a))
    (l : List (COp (n + 2 * G))) (D : Finset (Fin (n + 2 * G))) (c : Qubits (n + 2 * G)) : Prop where
  core : Core σ (run l) w
  supp : ∀ y, run l y ≠ 0 → ∀ i ∉ D, y i = c i
  unm : ∀ i, σ i = none → Fin.natAdd n i ∉ D ∧ c (Fin.natAdd n i) = false
  len : l.length + D.card ≤ 3 * g0
  cnt : mcount σ ≤ 2 * g0

lemma step_gate {w : Qubits (n + a) → ℂ} {g0 : ℕ} {σ l D c} (inv : Inv (G := G) w g0 σ l D c)
    (hg0 : g0 < G) (g : GateApp CliffordT (n + a)) :
    ∃ σ' l' D' c', Inv (G := G) (embedOp g.gate.mat g.wires *ᵥ w) (g0 + 1) σ' l' D' c' := by
  obtain ⟨gt, hmem, ω⟩ := g
  have har := cliffordT_arity gt hmem
  obtain ⟨σ', hmono, hC', hran, hcnt', hnone⟩ :=
    ensureList (n := n) (G := G) (u := run l) (w := w) (List.ofFn fun t => ω t) inv.core
      (by rw [List.length_ofFn]; have := inv.cnt; omega)
  have hran' : ∀ t, InRan (piOf (n := n) σ') (ω t) := fun t => hran _ (by simp)
  let f : Fin gt.arity → Fin (n + 2 * G) := fun t => Classical.choose (hran' t)
  have hf : ∀ t, piOf σ' (f t) = some (ω t) := fun t => Classical.choose_spec (hran' t)
  let ω' : Fin gt.arity ↪ Fin (n + 2 * G) := ⟨f, by
    intro t1 t2 h
    have h1 := hf t1; have h2 := hf t2
    rw [h] at h1; rw [h1] at h2
    exact ω.injective (Option.some.inj h2)⟩
  obtain ⟨o, ho⟩ := gate_op gt hmem ω'
  obtain ⟨hinj, hR, hsup⟩ := hC'
  refine ⟨σ', o :: l, D ∪ Finset.univ.image ω', c, ⟨hinj, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [run_cons, ho]
    exact rel_gate hR (pinj_piOf hinj) gt.mat ω ω' hf
  · intro i hi y hy
    rw [run_cons, ho] at hy
    have hi0 : Fin.natAdd n i ∉ Set.range ω' := by
      rintro ⟨t, ht⟩
      have := hf t
      rw [show f t = Fin.natAdd n i from ht, piOf_natAdd, hi] at this
      cases this
    refine supp_gate (c := false) (fun y hy => ?_) gt.mat ω' hi0 y hy
    have := inv.supp y hy (Fin.natAdd n i) (inv.unm i (hnone i hi)).1
    rw [(inv.unm i (hnone i hi)).2] at this
    exact this
  · intro y hy i hi
    rw [run_cons, ho] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hi
    exact supp_gate (fun y hy => inv.supp y hy i hi.1) gt.mat ω'
      (by rintro ⟨t, rfl⟩; exact hi.2 ⟨t, rfl⟩) y hy
  · intro i hi
    refine ⟨?_, (inv.unm i (hnone i hi)).2⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨(inv.unm i (hnone i hi)).1, ?_⟩
    rintro ⟨t, ht⟩
    have := hf t
    rw [show f t = Fin.natAdd n i from ht, piOf_natAdd, hi] at this
    cases this
  · have h1 : (D ∪ Finset.univ.image ω').card ≤ D.card + gt.arity := by
      calc _ ≤ D.card + (Finset.univ.image ω').card := Finset.card_union_le _ _
        _ ≤ D.card + gt.arity := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin gt.arity))) (f := ω')
          simp at this; omega
    have := inv.len
    simp only [List.length_cons]
    omega
  · have := inv.cnt
    simp only [List.length_ofFn] at hcnt'
    omega

end Sim
end P14

-- ===== B5


namespace P14
open QAlgorithms ConstOverheadCompile.Main
open Classical

section Sim2
variable {n a G : ℕ}

lemma step_measure {w : Qubits (n + a) → ℂ} {g0 : ℕ} {σ l D c} (inv : Inv (G := G) w g0 σ l D c)
    (q : Fin (n + a)) (b : Bool) :
    AdaptiveCircuit.proj q b *ᵥ w = 0 ∨
      ∃ σ' l' D' c', Inv (G := G) (AdaptiveCircuit.proj q b *ᵥ w) g0 σ' l' D' c' := by
  obtain ⟨hinj, hR, hsup⟩ := inv.core
  by_cases hq : InRan (piOf (n := n) σ) q
  · obtain ⟨i, hi⟩ := hq
    have hR' := rel_proj_mapped hR hi b
    by_cases hiD : i ∈ D
    · right
      refine ⟨σ, (4, i, i, b) :: l, D.erase i, Function.update c i b, ⟨hinj, ?_, ?_⟩, ?_, ?_, ?_, inv.cnt⟩
      · rw [run_cons, opMat_proj]; exact hR'
      · intro j hj y hy
        rw [run_cons, opMat_proj] at hy
        exact supp_proj_other (hsup j hj) i b y hy
      · intro y hy i' hi'
        rw [run_cons, opMat_proj] at hy
        by_cases hii : i' = i
        · subst hii; rw [Function.update_self]; exact supp_proj_self _ _ _ y hy
        · rw [Function.update_of_ne hii]
          have hi'D : i' ∉ D := fun h => hi' (Finset.mem_erase.mpr ⟨hii, h⟩)
          exact supp_proj_other (fun y hy => inv.supp y hy i' hi'D) i b y hy
      · intro j hj
        have hne : Fin.natAdd n j ≠ i := by
          rintro rfl; rw [piOf_natAdd, hj] at hi; cases hi
        refine ⟨fun h => (inv.unm j hj).1 (Finset.mem_of_mem_erase h), ?_⟩
        rw [Function.update_of_ne hne]; exact (inv.unm j hj).2
      · have := inv.len
        have h2 := Finset.card_erase_of_mem hiD
        have h3 : 0 < D.card := Finset.card_pos.mpr ⟨i, hiD⟩
        simp only [List.length_cons]; omega
    · have hui : ∀ y, run l y ≠ 0 → y i = c i := fun y hy => inv.supp y hy i hiD
      rw [supp_proj hui] at hR'
      by_cases hb : b = c i
      · right
        rw [if_pos hb] at hR'
        exact ⟨σ, l, D, c, ⟨hinj, hR', hsup⟩, inv.supp, inv.unm, inv.len, inv.cnt⟩
      · left
        rw [if_neg hb] at hR'
        funext x; rw [hR' x]; simp
  · have h := rel_proj_unmapped hR hq b
    by_cases hb : b = false
    · right
      rw [if_pos hb] at h
      rw [h]; exact ⟨σ, l, D, c, inv⟩
    · left; rw [if_neg hb] at h; exact h

lemma inv_init : Inv (n := n) (a := a) (G := G) (e0 (n + a)) 0 (fun _ => none) [] ∅
    (fun _ => false) := by
  refine ⟨⟨fun i _ _ h _ => (by simp at h), ?_, ?_⟩, ?_, ?_, by simp, ?_⟩
  · intro x
    have hnotin : ∀ q : Fin a, ¬ InRan (piOf (n := n) (fun _ : Fin (2 * G) => (none : Option (Fin a))))
        (Fin.natAdd n q) := by
      intro q h; rw [inRan_piOf_natAdd] at h; obtain ⟨i, hi⟩ := h; cases hi
    by_cases hc : ∀ p, ¬ InRan (piOf (n := n) (fun _ : Fin (2 * G) => (none : Option (Fin a)))) p →
        x p = false
    · rw [if_pos hc]
      show e0 (n + a) x = e0 (n + 2 * G) _
      unfold e0
      congr 1
      apply propext
      constructor
      · intro hx; subst hx
        funext i
        unfold pull
        split <;> rfl
      · intro hx
        funext p
        refine Fin.addCases (fun d => ?_) (fun q => ?_) p
        · have := congrFun hx (Fin.castAdd (2 * G) d)
          rwa [pull_some (piOf_castAdd _ d)] at this
        · exact hc _ (hnotin q)
    · rw [if_neg hc]
      push Not at hc
      obtain ⟨p, _, hp⟩ := hc
      show e0 (n + a) x = 0
      unfold e0
      rw [if_neg]
      intro hx; rw [hx] at hp; exact hp rfl
  · intro i _ y hy
    show y (Fin.natAdd n i) = false
    have : y = fun _ => false := by
      by_contra h; apply hy; show e0 _ y = 0; unfold e0; rw [if_neg h]
    rw [this]
  · intro y hy i _
    have : y = fun _ => false := by
      by_contra h; apply hy; show e0 _ y = 0; unfold e0; rw [if_neg h]
    rw [this]
  · intro i _; simp
  · simp [mcount]

lemma inv_leaf (ψ : Qubits n → ℂ) {w : Qubits (n + a) → ℂ} {g0 σ l D c}
    (inv : Inv (G := G) w g0 σ l D c) :
    nsq w = nsq (run l) ∧ hfid ψ w = hfid ψ (run l) := by
  obtain ⟨hinj, hR, hsup⟩ := inv.core
  exact ⟨nsq_transfer σ hinj hR hsup, hfid_transfer ψ σ hinj hR hsup⟩

/-- the right-hand side of the Markov-type inequality -/
noncomputable def RHS (ψ : Qubits n → ℂ) (δ : ℝ) (A : AdaptiveCircuit CliffordT (n + a))
    (w : Qubits (n + a) → ℂ) (g0 : ℕ) : ℝ :=
  (Ls nsq A w - Ls (hfid ψ) A w) / δ + (Es A w + g0 * Ls nsq A w) / G

lemma I_nonneg (ψ : Qubits n → ℂ) (hψ : nsq ψ = 1) (A : AdaptiveCircuit CliffordT (n + a))
    (w : Qubits (n + a) → ℂ) : 0 ≤ Ls nsq A w - Ls (hfid ψ) A w :=
  sub_nonneg.mpr (Ls_mono _ _ (hfid_le_nsq ψ hψ) A w)

lemma RHS_nonneg (ψ : Qubits n → ℂ) (hψ : nsq ψ = 1) (δ : ℝ) (hδ : 0 < δ) (hG : 0 < G)
    (A : AdaptiveCircuit CliffordT (n + a)) (w : Qubits (n + a) → ℂ) (g0 : ℕ) :
    0 ≤ RHS (G := G) ψ δ A w g0 := by
  unfold RHS
  have h1 := I_nonneg ψ hψ A w
  have h2 := Es_nonneg A w
  have h3 := Ls_nonneg nsq nsq_nonneg A w
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  positivity

theorem key (ψ : Qubits n → ℂ) (hψ : nsq ψ = 1) (hG : 0 < G) (δ : ℝ) (hδ : 0 < δ)
    (A : AdaptiveCircuit CliffordT (n + a)) :
    ∀ (w : Qubits (n + a) → ℂ) (g0 : ℕ) σ l D c, Inv (G := G) w g0 σ l D c →
      (∃ l' : List (COp (n + 2 * G)), l'.length ≤ 3 * G ∧ run l' ≠ 0 ∧
          (1 - δ) * nsq (run l') ≤ hfid ψ (run l')) ∨
        Ls nsq A w ≤ RHS (G := G) ψ δ A w g0 := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  have triv : ∀ (A : AdaptiveCircuit CliffordT (n + a)) w (g0 : ℕ), G ≤ g0 →
      Ls nsq A w ≤ RHS (G := G) ψ δ A w g0 := by
    intro A w g0 hg
    unfold RHS
    have h1 := I_nonneg ψ hψ A w
    have h2 := Es_nonneg A w
    have h3 := Ls_nonneg nsq nsq_nonneg A w
    have hg' : (G : ℝ) ≤ g0 := by exact_mod_cast hg
    have h4 : Ls nsq A w ≤ (Es A w + g0 * Ls nsq A w) / G := by
      rw [le_div_iff₀ hG']; nlinarith
    have h5 : 0 ≤ (Ls nsq A w - Ls (hfid ψ) A w) / δ := div_nonneg h1 hδ.le
    linarith
  induction A with
  | done =>
      intro w g0 σ l D c inv
      by_cases hg : G ≤ g0
      · exact Or.inr (triv _ w g0 hg)
      obtain ⟨hn, hh⟩ := inv_leaf ψ inv
      by_cases hgood : w ≠ 0 ∧ (1 - δ) * nsq w ≤ hfid ψ w
      · left
        refine ⟨l, ?_, ?_, ?_⟩
        · have := inv.len; omega
        · rw [← nsq_pos_iff, ← hn, nsq_pos_iff]; exact hgood.1
        · rw [← hn, ← hh]; exact hgood.2
      · right
        unfold RHS
        rw [Ls_done, Ls_done]
        simp only [Es, zero_add]
        have h3 : 0 ≤ (g0 : ℝ) * nsq w / G := by
          have := nsq_nonneg w; positivity
        by_cases hw : w = 0
        · subst hw; rw [nsq_zero, hfid_zero]; simp
        · have hlt : hfid ψ w < (1 - δ) * nsq w := by
            by_contra h; exact hgood ⟨hw, not_lt.mp h⟩
          have : nsq w ≤ (nsq w - hfid ψ w) / δ := by
            rw [le_div_iff₀ hδ]; nlinarith
          linarith
  | gate g k ih =>
      intro w g0 σ l D c inv
      by_cases hg : G ≤ g0
      · exact Or.inr (triv _ w g0 hg)
      obtain ⟨σ', l', D', c', inv'⟩ := step_gate inv (by omega) g
      rcases ih _ _ σ' l' D' c' inv' with h | h
      · exact Or.inl h
      · right
        unfold RHS at h ⊢
        rw [Ls_gate, Ls_gate]
        simp only [Es]
        have hle : Ls nsq k (embedOp g.gate.mat g.wires *ᵥ w) ≤ nsq w :=
          (Ls_nsq_le k _).trans (le_of_eq (nsq_unitary (cliffordT_embed_unitary g) w))
        have : (Es k (embedOp g.gate.mat g.wires *ᵥ w) +
            ((g0 + 1 : ℕ) : ℝ) * Ls nsq k (embedOp g.gate.mat g.wires *ᵥ w)) / G ≤
            (nsq w + Es k (embedOp g.gate.mat g.wires *ᵥ w) +
              (g0 : ℝ) * Ls nsq k (embedOp g.gate.mat g.wires *ᵥ w)) / G := by
          apply div_le_div_of_nonneg_right _ hG'.le
          push_cast; linarith
        linarith
  | measure q k ih =>
      intro w g0 σ l D c inv
      have hb : ∀ b, (∃ l' : List (COp (n + 2 * G)), l'.length ≤ 3 * G ∧ run l' ≠ 0 ∧
          (1 - δ) * nsq (run l') ≤ hfid ψ (run l')) ∨
          Ls nsq (k b) (AdaptiveCircuit.proj q b *ᵥ w) ≤
            RHS (G := G) ψ δ (k b) (AdaptiveCircuit.proj q b *ᵥ w) g0 := by
        intro b
        rcases step_measure inv q b with h0 | ⟨σ', l', D', c', inv'⟩
        · right; rw [h0, Ls_zero nsq nsq_zero]
          exact RHS_nonneg ψ hψ δ hδ hG _ _ _
        · exact ih b _ _ σ' l' D' c' inv'
      rcases hb false with h0 | h0
      · exact Or.inl h0
      rcases hb true with h1 | h1
      · exact Or.inl h1
      right
      unfold RHS at h0 h1 ⊢
      rw [Ls_measure, Ls_measure]
      simp only [Es]
      calc _ ≤ _ := add_le_add h0 h1
        _ = _ := by ring

end Sim2
end P14

-- ===== B6


namespace P14
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Classical

section Chan
variable {n a : ℕ}

def liftV (ψ : Qubits n → ℂ) : Fin 1 × Qubits n → ℂ := fun p => ψ p.2

/-- the data-register vector of branch `K` with ancilla outcome `j` -/
noncomputable def cvec (K : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ) (j : Qubits a) :
    Fin 1 × Qubits n → ℂ :=
  fun p => (K *ᵥ e0 (n + a)) (Fin.append p.2 j)

lemma append_false : Fin.append (fun _ : Fin n => false) (fun _ : Fin a => false) =
    (fun _ : Fin (n + a) => false) := by
  funext p; refine Fin.addCases (fun d => ?_) (fun q => ?_) p <;> simp

lemma zeroDataDM_eq : zeroDataDM n = Matrix.vecMulVec (liftV (e0 n)) (star (liftV (e0 n))) := by
  ext ⟨r, x⟩ ⟨r', y⟩
  simp only [zeroDataDM, Matrix.of_apply, Matrix.vecMulVec_apply, liftV, e0, Pi.star_apply]
  by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false <;> simp [hx, hy]

lemma kron_mulVec (K : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ) (j : Qubits a) :
    ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ AdaptiveCircuit.ancillaCompress K j) *ᵥ liftV (e0 n) =
      cvec K j := by
  funext ⟨r, x⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    liftV, e0, cvec, AdaptiveCircuit.ancillaCompress, Matrix.of_apply]
  rw [Fin.sum_univ_one]
  have hr : r = 0 := Subsingleton.elim _ _
  subst hr
  simp only [Matrix.one_apply_eq, one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [append_false]

lemma channel_eq (A : AdaptiveCircuit CliffordT (n + a)) :
    A.dataChannelRef 1 (zeroDataDM n) =
      ∑ j : Qubits a, ((AdaptiveCircuit.krausList A).map fun K =>
        Matrix.vecMulVec (cvec K j) (star (cvec K j))).sum := by
  unfold AdaptiveCircuit.dataChannelRef
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine List.map_congr_left fun K _ => ?_
  rw [zeroDataDM_eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    kron_mulVec]

lemma sum_list_swap {α ι M : Type*} [Fintype ι] [AddCommMonoid M] (l : List α)
    (f : ι → α → M) : ∑ j, (l.map (f j)).sum = (l.map fun K => ∑ j, f j K).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma vmv_herm {ι : Type} [Fintype ι] (x : ι → ℂ) : (Matrix.vecMulVec x (star x)).IsHermitian := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

lemma list_sum_herm {ι : Type} [Fintype ι] (l : List (Matrix ι ι ℂ)) (h : ∀ M ∈ l, M.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil => simp [Matrix.IsHermitian]
  | cons M ms ih =>
      simp only [List.sum_cons]
      exact (h M (by simp)).add (ih fun N hN => h N (by simp [hN]))

lemma channel_herm (A : AdaptiveCircuit CliffordT (n + a)) :
    (A.dataChannelRef 1 (zeroDataDM n)).IsHermitian := by
  rw [channel_eq]
  refine Finset.sum_induction _ (fun M : Matrix (Fin 1 × Qubits n) (Fin 1 × Qubits n) ℂ => M.IsHermitian)
    (fun A B hA hB => hA.add hB) (by simp [Matrix.IsHermitian]) ?_
  intro j _
  apply list_sum_herm
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨K, _, rfl⟩ := hM
  exact vmv_herm _

lemma list_sum_ofReal {α : Type*} (l : List α) (h : α → ℝ) :
    (l.map fun K => ((h K : ℝ) : ℂ)).sum = (((l.map h).sum : ℝ) : ℂ) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma channel_trace (A : AdaptiveCircuit CliffordT (n + a)) :
    (A.dataChannelRef 1 (zeroDataDM n)).trace = ((Ls nsq A (e0 (n + a)) : ℝ) : ℂ) := by
  rw [channel_eq, Matrix.trace_sum]
  simp_rw [Matrix.trace_list_sum, List.map_map]
  rw [sum_list_swap]
  unfold Ls
  rw [← list_sum_ofReal]
  congr 1
  refine List.map_congr_left fun K _ => ?_
  simp only [Function.comp_apply, Matrix.trace_vecMulVec]
  rw [nsq_split, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_sum]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, cvec, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Chan
end P14

-- ===== B7


namespace P14
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Classical

section Fid2
variable {n a : ℕ}

noncomputable def qform {ι : Type} [Fintype ι] (Ψ : ι → ℂ) : Matrix ι ι ℂ →+ ℂ where
  toFun M := star Ψ ⬝ᵥ (M *ᵥ Ψ)
  map_zero' := by simp
  map_add' A B := by simp [Matrix.add_mulVec, dotProduct_add]

lemma qform_vmv {ι : Type} [Fintype ι] (Ψ c : ι → ℂ) :
    qform Ψ (Matrix.vecMulVec c (star c)) = (((‖star Ψ ⬝ᵥ c‖ ^ 2 : ℝ)) : ℂ) := by
  show star Ψ ⬝ᵥ (Matrix.vecMulVec c (star c) *ᵥ Ψ) = _
  have h1 : Matrix.vecMulVec c (star c) *ᵥ Ψ = (star c ⬝ᵥ Ψ) • c := by
    funext i; simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm,
      mul_left_comm]
  rw [h1, dotProduct_smul, smul_eq_mul]
  have h2 : star c ⬝ᵥ Ψ = star (star Ψ ⬝ᵥ c) := by
    simp [dotProduct, star_sum, mul_comm]
  rw [h2, Complex.star_def, Complex.conj_mul']; push_cast; ring

lemma channel_fid (ψ : Qubits n → ℂ) (A : AdaptiveCircuit CliffordT (n + a)) :
    star (liftV ψ) ⬝ᵥ (A.dataChannelRef 1 (zeroDataDM n) *ᵥ liftV ψ) =
      ((Ls (hfid ψ) A (e0 (n + a)) : ℝ) : ℂ) := by
  change qform (liftV ψ) _ = _
  rw [channel_eq, map_sum]
  simp_rw [map_list_sum, List.map_map]
  rw [sum_list_swap]
  unfold Ls
  rw [← list_sum_ofReal]
  congr 1
  refine List.map_congr_left fun K _ => ?_
  simp only [Function.comp_apply, qform_vmv]
  unfold hfid
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 3
  simp only [amp, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, cvec, liftV, Pi.star_apply]

end Fid2

section TN
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tn_bounds (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (Ψ : ι → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    (ε : ℝ) (hX : WildeQIT.traceNorm (ρ - Matrix.vecMulVec Ψ (star Ψ)) ≤ ε) :
    1 - ε ≤ ρ.trace.re ∧ ρ.trace.re - (star Ψ ⬝ᵥ (ρ *ᵥ Ψ)).re ≤ ε := by
  set P := Matrix.vecMulVec Ψ (star Ψ) with hP
  set X := ρ - P
  have hXh : X.IsHermitian := hρ.sub (vmv_herm Ψ)
  have htrP : P.trace = 1 := by rw [Matrix.trace_vecMulVec, dotProduct_comm, hΨ]
  have hPΨ : P *ᵥ Ψ = Ψ := by
    funext i; simp only [hP, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    have : ∑ x, Ψ i * star Ψ x * Ψ x = Ψ i * (star Ψ ⬝ᵥ Ψ) := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    rw [this, hΨ, mul_one]
  have htrPX : (P * X).trace = star Ψ ⬝ᵥ (X *ᵥ Ψ) := by
    rw [hP, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  have hPP : P * P = P := by
    rw [hP, Matrix.vecMulVec_mul]
    congr 1
    funext i
    simp only [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct]
    have : ∑ x, star Ψ x * (Ψ x * star Ψ i) = (star Ψ ⬝ᵥ Ψ) * star Ψ i := by
      simp [dotProduct, Finset.sum_mul, mul_assoc]
    rw [this, hΨ, one_mul]
  have hPh : Pᴴ = P := vmv_herm Ψ
  have hU1 : (1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := one_mem _
  have hU2 : (-1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  have hU3 : (1 - 2 • P : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hPh]
    simp only [star_trivial]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hPP]
    rw [show (2 : ℕ) * 2 = 4 by rfl]
    module
  have b1 := t9s1_re_trace_unitary_mul_le hXh hU1
  have b2 := t9s1_re_trace_unitary_mul_le hXh hU2
  have b3 := t9s1_re_trace_unitary_mul_le hXh hU3
  have hFX : star Ψ ⬝ᵥ (X *ᵥ Ψ) = star Ψ ⬝ᵥ (ρ *ᵥ Ψ) - 1 := by
    simp only [X, Matrix.sub_mulVec, dotProduct_sub, hPΨ, hΨ]
  rw [one_mul] at b1
  rw [neg_one_mul, Matrix.trace_neg] at b2
  rw [sub_mul, one_mul, Matrix.trace_sub, smul_mul_assoc, Matrix.trace_smul, htrPX, hFX] at b3
  have htrX : X.trace = ρ.trace - 1 := by simp only [X, Matrix.trace_sub, htrP]
  rw [htrX] at b1 b2 b3
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, nsmul_eq_mul, Complex.mul_re] at b1 b2 b3
  norm_num at b3
  constructor <;> linarith

end TN
end P14

-- ===== B8


namespace P14
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Classical

lemma two_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ψ φ v : E)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ‖⟪ψ, v⟫_ℂ‖ ^ 2 + ‖⟪φ, v⟫_ℂ‖ ^ 2 ≤ (1 + ‖⟪ψ, φ⟫_ℂ‖) * ‖v‖ ^ 2 := by
  set s := ⟪ψ, v⟫_ℂ
  set t := ⟪φ, v⟫_ℂ
  set c := ⟪ψ, φ⟫_ℂ
  set S := ‖s‖ ^ 2 + ‖t‖ ^ 2
  set z := s • ψ + t • φ
  have hzv : ⟪z, v⟫_ℂ = (S : ℂ) := by
    simp only [z, S]
    rw [inner_add_left (𝕜 := ℂ), inner_smul_left (𝕜 := ℂ), inner_smul_left (𝕜 := ℂ)]
    rw [Complex.conj_mul', Complex.conj_mul']; push_cast; ring
  have hz : ‖z‖ ^ 2 ≤ S * (1 + ‖c‖) := by
    simp only [z]
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, hψ, hφ, inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ)]
    have h1 : RCLike.re ((starRingEnd ℂ) s * (t * c)) ≤ ‖s‖ * ‖t‖ * ‖c‖ := by
      refine (RCLike.re_le_norm _).trans (le_of_eq ?_)
      simp [norm_mul, mul_assoc]
    have h2 : 2 * (‖s‖ * ‖t‖) ≤ S := by
      simp only [S]; nlinarith [sq_nonneg (‖s‖ - ‖t‖)]
    have h3 : 0 ≤ ‖c‖ := norm_nonneg _
    simp only [S] at h2 ⊢
    nlinarith
  have hS0 : 0 ≤ S := by positivity
  have hcs := norm_inner_le_norm (𝕜 := ℂ) z v
  rw [hzv, Complex.norm_real, Real.norm_of_nonneg hS0] at hcs
  rcases hS0.lt_or_eq with hSpos | hS
  · have h4 : S ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS0 hcs 2
    have h5 : S ^ 2 ≤ S * (1 + ‖c‖) * ‖v‖ ^ 2 :=
      h4.trans (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
    have : S ≤ (1 + ‖c‖) * ‖v‖ ^ 2 := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h hSpos
      nlinarith
    exact this
  · show S ≤ _
    rw [← hS]; positivity

section Ov
variable {n m : ℕ}

noncomputable def ovl (ψ φ : Qubits n → ℂ) : ℂ := ∑ x, star (ψ x) * φ x

lemma hfid_pair (ψ φ : Qubits n → ℂ) (hψ : nsq ψ = 1) (hφ : nsq φ = 1) (u : Qubits (n + m) → ℂ) :
    hfid ψ u + hfid φ u ≤ (1 + ‖ovl ψ φ‖) * nsq u := by
  have hnorm : ∀ f : Qubits n → ℂ, ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Qubits n))‖ ^ 2 = nsq f := by
    intro f; simp [EuclideanSpace.norm_sq_eq, nsq]
  have hinner : ∀ f g : Qubits n → ℂ, inner ℂ (WithLp.toLp 2 f : EuclideanSpace ℂ (Qubits n))
      (WithLp.toLp 2 g) = ∑ i, star (f i) * g i := by
    intro f g; simp [PiLp.inner_apply, mul_comm]
  have hn1 : ∀ f : Qubits n → ℂ, nsq f = 1 →
      ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Qubits n))‖ = 1 := by
    intro f hf
    have := hnorm f
    rw [hf] at this
    have h0 := norm_nonneg (WithLp.toLp 2 f : EuclideanSpace ℂ (Qubits n))
    nlinarith
  unfold hfid
  rw [nsq_split, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have := two_proj (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Qubits n)) (WithLp.toLp 2 φ)
    (WithLp.toLp 2 (fun x => u (Fin.append x y))) (hn1 ψ hψ) (hn1 φ hφ)
  rw [hinner, hinner, hinner, hnorm] at this
  unfold amp ovl
  have e : nsq (fun x => u (Fin.append x y)) = ∑ x, ‖u (Fin.append x y)‖ ^ 2 := rfl
  rw [e] at this
  exact this

end Ov
end P14

-- ===== B9


namespace P14
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Classical

section Prod
variable {n : ℕ}

noncomputable def psiθ (θ : Fin n → ℝ) : Qubits n → ℂ := fun x => ∏ j, resourceVec (θ j) (x j)

lemma resourceVec_apply (θ : ℝ) (b : Bool) :
    resourceVec θ b = (if b then Complex.exp ((θ : ℂ) * Complex.I) else 1) *
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec_diagonal]

lemma equatorial_eq (θ : Fin n → ℝ) :
    equatorialProductDM θ = Matrix.vecMulVec (liftV (psiθ θ)) (star (liftV (psiθ θ))) := by
  ext ⟨r, x⟩ ⟨r', y⟩
  simp [equatorialProductDM, productDM, Matrix.vecMulVec_apply, liftV, psiθ]

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

lemma pair_sum (θ θ' : ℝ) :
    ∑ b : Bool, star (resourceVec θ b) * resourceVec θ' b =
      (1 + Complex.exp (((θ' - θ : ℝ) : ℂ) * Complex.I)) / 2 := by
  rw [Fintype.sum_bool]
  simp only [resourceVec_apply, Bool.false_eq_true, if_true, if_false, star_mul', star_one, one_mul]
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hs]
  have he : star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ' : ℂ) * Complex.I) =
      Complex.exp (((θ' - θ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [Complex.conj_ofReal]; push_cast; ring
  calc _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          (1 + star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ' : ℂ) * Complex.I)) := by
        ring
    _ = _ := by rw [sqrt2_inv_sq, he]; ring

lemma ovl_psi (θ θ' : Fin n → ℝ) :
    ovl (psiθ θ) (psiθ θ') = ∏ j, (1 + Complex.exp (((θ' j - θ j : ℝ) : ℂ) * Complex.I)) / 2 := by
  unfold ovl psiθ
  simp_rw [← pair_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

lemma nsq_psi (θ : Fin n → ℝ) : nsq (psiθ θ) = 1 := by
  have h := ovl_psi θ θ
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
  norm_num at h
  unfold ovl at h
  have : ((nsq (psiθ θ) : ℝ) : ℂ) = 1 := by
    rw [← h]; unfold nsq; push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  exact_mod_cast this

lemma liftV_norm (ψ : Qubits n → ℂ) : star (liftV ψ) ⬝ᵥ liftV ψ = ((nsq ψ : ℝ) : ℂ) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, liftV, Pi.star_apply, nsq]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

lemma norm_sq_half (Δ : ℝ) :
    ‖(1 + Complex.exp ((Δ : ℂ) * Complex.I)) / 2‖ ^ 2 = (1 + Real.cos Δ) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 + Complex.exp ((Δ : ℂ) * Complex.I)) / 2).re = (1 + Real.cos Δ) / 2 := by
    simp [Complex.exp_ofReal_mul_I_re, Complex.div_re]
  have him : ((1 + Complex.exp ((Δ : ℂ) * Complex.I)) / 2).im = Real.sin Δ / 2 := by
    simp [Complex.exp_ofReal_mul_I_im, Complex.div_im]
  rw [hre, him]
  have := Real.sin_sq_add_cos_sq Δ
  nlinarith

lemma factor_le_one (Δ : ℝ) : ‖(1 + Complex.exp ((Δ : ℂ) * Complex.I)) / 2‖ ≤ 1 := by
  have h := norm_sq_half Δ
  have := Real.cos_le_one Δ
  have h0 := norm_nonneg ((1 + Complex.exp ((Δ : ℂ) * Complex.I)) / 2)
  nlinarith

lemma factor_far (s Δ : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hΔ1 : s ≤ |Δ|) (hΔ2 : |Δ| ≤ 1) :
    ‖(1 + Complex.exp ((Δ : ℂ) * Complex.I)) / 2‖ ^ 2 ≤ 1 - (s / Real.pi) ^ 2 := by
  rw [norm_sq_half, ← Real.cos_abs]
  have hpi := Real.pi_gt_three
  have hc : Real.cos |Δ| ≤ Real.cos s :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs.le (by linarith) hΔ1
  have hcs : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (s / 2)
    have h2 := Real.sin_sq_add_cos_sq (s / 2)
    rw [show 2 * (s / 2) = s by ring] at h1
    linarith
  have hsin : 2 / Real.pi * (s / 2) ≤ Real.sin (s / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hs' : s / Real.pi = 2 / Real.pi * (s / 2) := by field_simp
  have h0 : 0 ≤ s / Real.pi := by positivity
  rw [hs'] at h0 ⊢
  nlinarith

end Prod
end P14

-- ===== B10


namespace P14
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Classical

lemma zeroInput_eq (K : ℕ) : zeroInputDM K = Matrix.vecMulVec (e0 K) (star (e0 K)) := by
  ext x y
  simp only [zeroInputDM, zeroDataDM, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.vecMulVec_apply, e0, Pi.star_apply]
  by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false <;> simp [hx, hy]

lemma branch {n a : ℕ} (θ : Fin n → ℝ) (A : AdaptiveCircuit CliffordT (n + a)) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (G : ℕ) (hG : 0 < G)
    (hTN : WildeQIT.traceNorm (A.dataChannelRef 1 (zeroDataDM n) - equatorialProductDM θ) ≤ 2 * ε)
    (hE : A.expectedCountIn Set.univ (zeroInputDM (n + a)) * 4 ≤ G) :
    ∃ l : List (COp (n + 2 * G)), l.length ≤ 3 * G ∧ run l ≠ 0 ∧
      (1 - 8 * ε) * nsq (run l) ≤ hfid (psiθ θ) (run l) := by
  have hψ := nsq_psi θ
  have hΨ : star (liftV (psiθ θ)) ⬝ᵥ liftV (psiθ θ) = 1 := by rw [liftV_norm, hψ]; simp
  rw [equatorial_eq] at hTN
  obtain ⟨b1, b2⟩ := tn_bounds _ (channel_herm A) _ hΨ _ hTN
  rw [channel_trace, Complex.ofReal_re] at b1 b2
  rw [channel_fid, Complex.ofReal_re] at b2
  rw [zeroInput_eq, expectedCount_eq_Es] at hE
  rcases key (G := G) (psiθ θ) hψ hG (8 * ε) (by linarith) A (e0 (n + a)) 0 _ _ _ _ inv_init
    with h | h
  · exact h
  · exfalso
    unfold RHS at h
    have hG' : (0 : ℝ) < G := by exact_mod_cast hG
    have h1 : (Ls nsq A (e0 (n + a)) - Ls (hfid (psiθ θ)) A (e0 (n + a))) / (8 * ε) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (Es A (e0 (n + a)) + ((0 : ℕ) : ℝ) * Ls nsq A (e0 (n + a))) / G ≤ 1 / 4 := by
      rw [div_le_iff₀ hG']; push_cast; linarith
    linarith

lemma run_nops {K : ℕ} (o : COp K) (ho : opMat o = 1) (k : ℕ) (l : List (COp K)) :
    run (List.replicate k o ++ l) = run l := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, run_cons, ih, ho, Matrix.one_mulVec]

lemma opMat_zero {K : ℕ} (o : COp K) (h : o.1 = 0) : opMat o = 1 := by
  simp [opMat, h]

lemma pad {K L : ℕ} (o : COp K) (ho : o.1 = 0) (l : List (COp K)) (hl : l.length ≤ L) :
    ∃ v : List.Vector (COp K) L, run v.toList = run l :=
  ⟨⟨List.replicate (L - l.length) o ++ l, by simp; omega⟩, run_nops o (opMat_zero o ho) _ l⟩

end P14

-- ===== B11


namespace P14
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Classical

lemma nat_sub_abs_ge_one (a b : ℕ) (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne h with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

lemma nat_sub_abs_le (a b K : ℕ) (ha : a ≤ K) (hb : b ≤ K) : |(a : ℝ) - b| ≤ K := by
  have ha' : (a : ℝ) ≤ K := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ K := by exact_mod_cast hb
  rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a), (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

lemma grid_far {n : ℕ} (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (K : ℕ) (hK : (K : ℝ) * s ≤ 1)
    (k k' : Fin n → Fin (K + 1)) (hne : k ≠ k') :
    ‖ovl (psiθ (fun j => s * ((k j : ℕ) : ℝ))) (psiθ (fun j => s * ((k' j : ℕ) : ℝ)))‖ ^ 2 ≤
      1 - (s / Real.pi) ^ 2 := by
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
  rw [ovl_psi, norm_prod]
  set c : Fin n → ℝ := fun j =>
    ‖(1 + Complex.exp (((s * ((k' j : ℕ) : ℝ) - s * ((k j : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) / 2‖
  have hc1 : ∀ j, c j ≤ 1 := fun j => factor_le_one _
  have hc0 : ∀ j, 0 ≤ c j := fun j => norm_nonneg _
  have hfar : c j0 ^ 2 ≤ 1 - (s / Real.pi) ^ 2 := by
    apply factor_far s _ hs hs1
    · rw [← mul_sub, abs_mul, abs_of_pos hs]
      have := nat_sub_abs_ge_one (k' j0) (k j0) (fun h => hj0 (Fin.ext h).symm)
      nlinarith
    · rw [← mul_sub, abs_mul, abs_of_pos hs]
      have := nat_sub_abs_le (k' j0) (k j0) K (Nat.lt_succ_iff.mp (k' j0).2)
        (Nat.lt_succ_iff.mp (k j0).2)
      nlinarith
  have hprod : ∏ j, c j ≤ c j0 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
    have : ∏ j ∈ Finset.univ.erase j0, c j ≤ 1 :=
      Finset.prod_le_one (fun j _ => hc0 j) (fun j _ => hc1 j)
    nlinarith [hc0 j0]
  have hp0 : 0 ≤ ∏ j, c j := Finset.prod_nonneg fun j _ => hc0 j
  calc (∏ j, c j) ^ 2 ≤ c j0 ^ 2 := pow_le_pow_left₀ hp0 hprod 2
    _ ≤ _ := hfar

lemma inj_core {n m : ℕ} (u : Qubits (n + m) → ℂ) (hu : u ≠ 0) (ψ φ : Qubits n → ℂ)
    (hψ : nsq ψ = 1) (hφ : nsq φ = 1) (δ : ℝ)
    (h1 : (1 - δ) * nsq u ≤ hfid ψ u) (h2 : (1 - δ) * nsq u ≤ hfid φ u) :
    2 * (1 - δ) ≤ 1 + ‖ovl ψ φ‖ := by
  have hp := (nsq_pos_iff u).mpr hu
  have := hfid_pair ψ φ hψ hφ u
  by_contra h
  push Not at h
  nlinarith

lemma card_cop (K : ℕ) : Fintype.card (COp K) = 10 * K ^ 2 := by
  simp [COp, Fintype.card_prod]; ring

end P14

open P14 in
theorem solution (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ k ≤ f n) :
    ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ θ : Fin n → ℝ, (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ (a : ℕ) (A : ConstOverheadCompile.Main.AdaptiveCircuit
            ConstOverheadCompile.Main.CliffordT (n + a)),
          WildeQIT.traceDist (A.dataChannelRef 1 (ConstOverheadCompile.Main.Supplement.zeroDataDM n))
              (ConstOverheadCompile.Main.Supplement.equatorialProductDM θ) / 2
              ≤ 1 / f n →
            C * (n : ℝ) < A.expectedCountIn Set.univ
              (ConstOverheadCompile.Main.Supplement.zeroInputDM (n + a)) := by
  intro C hC
  set d : ℕ := ⌈C⌉₊ with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    have := Nat.ceil_pos.mpr hC; omega)
  have hCd : C ≤ d := Nat.le_ceil C
  set B : ℕ := (10 * (8 * d + 1) ^ 2) ^ (12 * d) with hB
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by positivity)
  have hfk := hf (48 * d + 1)
  rw [Filter.eventually_atTop] at hfk ⊢
  obtain ⟨N1, hN1⟩ := hfk
  refine ⟨max N1 (max 1 (400 * B ^ 2)), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnB : 400 * B ^ 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hfn := hN1 n (le_trans (le_max_left _ _) hn)
  set F := f n with hFdef
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (48 * d) := one_le_pow₀ hnR
  have hF : (400 * (B : ℝ) ^ 2) * (n : ℝ) ^ (48 * d) ≤ F := by
    have hnB' : (400 * (B : ℝ) ^ 2) ≤ n := by exact_mod_cast hnB
    calc (400 * (B : ℝ) ^ 2) * (n : ℝ) ^ (48 * d) ≤ n * (n : ℝ) ^ (48 * d) :=
          mul_le_mul_of_nonneg_right hnB' (by positivity)
      _ = (n : ℝ) ^ (48 * d + 1) := by ring
      _ ≤ F := hfn
  have hB1R : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hF400 : 400 ≤ F := by nlinarith
  have hFpos : 0 < F := by linarith
  set ε : ℝ := 1 / F with hε
  have hε0 : 0 < ε := by positivity
  have hε400 : ε ≤ 1 / 400 := by
    rw [hε]; exact one_div_le_one_div_of_le (by norm_num) hF400
  set r : ℝ := Real.sqrt F with hr
  have hr20 : 20 ≤ r := by
    rw [hr, Real.le_sqrt (by norm_num) hFpos.le]; linarith
  have hrr : r ^ 2 = F := Real.sq_sqrt hFpos.le
  set s : ℝ := 20 / r with hs
  have hspos : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact hr20
  have hs2 : s ^ 2 = 400 * ε := by rw [hs, hε, div_pow, hrr]; ring
  set K : ℕ := ⌊r / 20⌋₊ with hK
  have hKs : (K : ℝ) * s ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ r / 20 by positivity)
    rw [← hK] at this
    rw [hs]
    calc (K : ℝ) * (20 / r) ≤ (r / 20) * (20 / r) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 := by field_simp
  have hK1 : r / 20 < (K : ℝ) + 1 := by rw [hK]; exact Nat.lt_floor_add_one _
  set G : ℕ := 4 * d * n with hG
  have hGpos : 0 < G := by positivity
  by_contra hcon
  push Not at hcon
  let θk : (Fin n → Fin (K + 1)) → Fin n → ℝ := fun k j => s * ((k j : ℕ) : ℝ)
  have hθk : ∀ k j, θk k j ∈ Set.Icc (0 : ℝ) 1 := by
    intro k j
    constructor
    · positivity
    · have : ((k j : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (k j).2
      calc s * ((k j : ℕ) : ℝ) ≤ s * K := mul_le_mul_of_nonneg_left this hspos.le
        _ ≤ 1 := by linarith
  have hex : ∀ k : Fin n → Fin (K + 1), ∃ v : List.Vector (COp (n + 2 * G)) (3 * G),
      run v.toList ≠ 0 ∧ (1 - 8 * ε) * nsq (run v.toList) ≤ hfid (psiθ (θk k)) (run v.toList) := by
    intro k
    obtain ⟨a, A, hTD, hE⟩ := hcon (θk k) (hθk k)
    obtain ⟨l, hl, hl0, hl1⟩ := branch (θk k) A ε hε0 (by linarith) G hGpos
      (by
        have : WildeQIT.traceDist (A.dataChannelRef 1 (ConstOverheadCompile.Main.Supplement.zeroDataDM n))
            (ConstOverheadCompile.Main.Supplement.equatorialProductDM (θk k)) =
          WildeQIT.traceNorm (A.dataChannelRef 1 (ConstOverheadCompile.Main.Supplement.zeroDataDM n) -
            ConstOverheadCompile.Main.Supplement.equatorialProductDM (θk k)) := rfl
        rw [← this]
        have h2 : ε = 1 / f n := rfl
        linarith)
      (by
        have hGR : (G : ℝ) = 4 * d * n := by rw [hG]; push_cast; ring
        rw [hGR]
        have : C * n ≤ d * n := mul_le_mul_of_nonneg_right hCd (by positivity)
        linarith)
    obtain ⟨v, hv⟩ := pad (L := 3 * G) ((0 : Fin 5), ⟨0, by omega⟩, ⟨0, by omega⟩, false) rfl l hl
    exact ⟨v, by rw [hv]; exact hl0, by rw [hv]; exact hl1⟩
  choose V hV0 hV1 using hex
  have hinj : Function.Injective V := by
    intro k k' hkk
    by_contra hne
    have h1 := hV1 k
    have h2 := hV1 k'
    rw [hkk] at h1
    have hc := inj_core _ (hV0 k') _ _ (nsq_psi _) (nsq_psi _) (8 * ε) h1 h2
    have hfar := grid_far s hspos hs1 K hKs k k' hne
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    have hsp : 40 * ε ≤ (s / Real.pi) ^ 2 := by
      rw [div_pow, hs2, le_div_iff₀ (by positivity)]
      have hp2 : Real.pi ^ 2 ≤ 10 := by nlinarith
      have := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ 40 * ε)
      linarith
    have hov0 : 0 ≤ 1 - 16 * ε := by linarith
    have hov : 1 - 16 * ε ≤ ‖ovl (psiθ (θk k)) (psiθ (θk k'))‖ := by linarith
    have : (1 - 16 * ε) ^ 2 ≤ ‖ovl (psiθ (θk k)) (psiθ (θk k'))‖ ^ 2 :=
      pow_le_pow_left₀ hov0 hov 2
    nlinarith
  have hcard := Fintype.card_le_of_injective V hinj
  rw [card_vector, card_cop] at hcard
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  -- (10 (n+2G)^2)^(3G) < (K+1)^n
  have hbase : (10 * (n + 2 * G) ^ 2) ^ (12 * d) < K + 1 := by
    have heq : (10 * (n + 2 * G) ^ 2) ^ (12 * d) = B * n ^ (24 * d) := by
      rw [hB, hG]
      rw [show n + 2 * (4 * d * n) = (8 * d + 1) * n by ring, mul_pow (8 * d + 1) n 2, ← mul_assoc,
        mul_pow _ (n ^ 2), ← pow_mul, show 2 * (12 * d) = 24 * d by ring]
    rw [heq]
    have : ((B * n ^ (24 * d) : ℕ) : ℝ) < (K : ℝ) + 1 := by
      push_cast
      have hsq : (20 * (B : ℝ) * (n : ℝ) ^ (24 * d)) ^ 2 ≤ F := by
        calc (20 * (B : ℝ) * (n : ℝ) ^ (24 * d)) ^ 2 = 400 * (B : ℝ) ^ 2 * (n : ℝ) ^ (48 * d) := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring_nf
          _ ≤ F := hF
      have : 20 * (B : ℝ) * (n : ℝ) ^ (24 * d) ≤ r := by
        rw [hr, Real.le_sqrt (by positivity) hFpos.le]; exact hsq
      linarith
    exact_mod_cast this
  have hlt : (10 * (n + 2 * G) ^ 2) ^ (3 * G) < (K + 1) ^ n := by
    rw [show 3 * G = 12 * d * n by rw [hG]; ring, pow_mul]
    exact Nat.pow_lt_pow_left hbase (by omega)
  omega


