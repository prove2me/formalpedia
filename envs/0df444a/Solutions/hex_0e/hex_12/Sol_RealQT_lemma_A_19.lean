-- Prove2me | solution 1 for RealQT.lemma_A_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:13:42.103429+00:00
-- url     : https://prove2.me/submissions/cae92bba-af5e-4d93-bf65-a653192c474f

import Mathlib
import Definitions.hex_2d.hex_85.Def_RealQT_reloc
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_13.hex_b1.Thm_RealQT_corollary_B_6
import Theorems.hex_68.hex_13.Thm_RealQT_proposition_B_4

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-! ### Kronecker helpers -/

private lemma neg_kron {α β γ δ : Type*} (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private lemma kron_neg {α β γ δ : Type*} (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private lemma kron_sub {α β γ δ : Type*} (A : Matrix α β ℝ) (B C : Matrix γ δ ℝ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [Matrix.kroneckerMap_apply, mul_sub]

/-! ### Products over the folds -/

/-- `K₁ ⊗ ⋯ ⊗ Kₙ` on `(ℝ²)^{⊗n}`. -/
private def piProd {n : ℕ} (K : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  Matrix.of fun x y => ∏ k, K k (x k) (y k)

private lemma piProd_mul {n : ℕ} (K L : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    piProd K * piProd L = piProd (fun k => K k * L k) := by
  ext x z
  simp only [piProd, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.prod_mul_distrib]

private lemma piProd_transpose {n : ℕ} (K : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    (piProd K)ᵀ = piProd (fun k => (K k)ᵀ) := by
  ext x y
  simp [piProd, Matrix.transpose_apply]

private lemma trace_piProd {n : ℕ} (K : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    (piProd K).trace = ∏ k, (K k).trace := by
  simp only [Matrix.trace, piProd, Matrix.diag, Matrix.of_apply]
  rw [Fintype.prod_sum]

private lemma piProd_one {n : ℕ} : piProd (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext x y
  simp only [piProd, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h k => congrFun h k⟩

/-- Changing the factor at one fold by a sign changes the product by that sign. -/
private lemma piProd_neg_at {n : ℕ} (j : Fin n) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    piProd (fun k => if k = j then -A else B k) = -piProd (fun k => if k = j then A else B k) := by
  ext x y
  simp only [piProd, Matrix.of_apply, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    if_pos rfl, if_pos rfl, Matrix.neg_apply]
  have : ∏ k ∈ Finset.univ.erase j, (if k = j then -A else B k) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase j, (if k = j then A else B k) (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.ne_of_mem_erase hk), if_neg (Finset.ne_of_mem_erase hk)]
  rw [this]
  ring

/-- `J` on fold `j`, identity elsewhere. -/
private def Kj {n : ℕ} (j : Fin n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k => if k = j then J2 else I2

private lemma Jat_eq {n : ℕ} (j : Fin n) : Jat j = piProd (Kj j) := by
  ext x y
  simp only [Jat, piProd, Kj, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [if_neg (Finset.ne_of_mem_erase hk)]

private lemma J2_sq : J2 * J2 = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma J2_T : J2ᵀ = -J2 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [J2]

private lemma I2_eq : I2 = 1 := rfl

private lemma Jat_sq {n : ℕ} (j : Fin n) : Jat j * Jat j = -1 := by
  rw [Jat_eq, piProd_mul]
  have : (fun k => Kj j k * Kj j k) = (fun k => if k = j then -(1 : Matrix (Fin 2) (Fin 2) ℝ) else 1) := by
    funext k
    simp only [Kj]
    split_ifs
    · exact J2_sq
    · rw [I2_eq, Matrix.mul_one]
  rw [this, piProd_neg_at]
  have h2 : (fun k : Fin n => if k = j then (1 : Matrix (Fin 2) (Fin 2) ℝ) else 1) = fun _ => 1 := by
    funext k; split_ifs <;> rfl
  rw [h2, piProd_one]

private lemma Jat_T {n : ℕ} (j : Fin n) : (Jat j)ᵀ = -Jat j := by
  rw [Jat_eq, piProd_transpose]
  have : (fun k => (Kj j k)ᵀ) = (fun k => if k = j then -J2 else I2) := by
    funext k
    simp only [Kj]
    split_ifs
    · exact J2_T
    · rw [I2_eq, Matrix.transpose_one]
  rw [this, piProd_neg_at]
  rfl

private lemma trace_J2 : J2.trace = 0 := by simp [J2, Matrix.trace, Fin.sum_univ_two]

private lemma trace_one2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The traces of the monomials against `J` at fold `j`. -/
private lemma trace_mon_Jat {n : ℕ} (j : Fin n) (v : Fin n → Fin 2) :
    (piProd (fun k => J2 ^ (v k : ℕ)) * Jat j).trace =
      if v = Pi.single j 1 then -(2 : ℝ) ^ n else 0 := by
  rw [Jat_eq, piProd_mul, trace_piProd]
  have hfac : ∀ k, (J2 ^ (v k : ℕ) * Kj j k).trace =
      if k = j then (if v k = 0 then 0 else -2) else (if v k = 0 then 2 else 0) := by
    intro k
    simp only [Kj]
    have hv : v k = 0 ∨ v k = 1 := by
      rcases Fin.exists_fin_two.mp ⟨v k, rfl⟩ with h | h
      · exact Or.inl h
      · exact Or.inr h
    split_ifs with hk h0 h0
    · rw [h0]; simp [trace_J2]
    · have h1 : v k = 1 := hv.resolve_left h0
      rw [h1]; simp [J2_sq, Matrix.trace_neg, trace_one2]
    · rw [h0]; simp [I2_eq, trace_one2]
    · have h1 : v k = 1 := hv.resolve_left h0
      rw [h1]; simp [I2_eq, trace_J2]
  simp only [hfac]
  split_ifs with hv
  · subst hv
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl, Pi.single_eq_same]
    have : ∏ k ∈ Finset.univ.erase j,
        (if k = j then (if (Pi.single j (1 : Fin 2) : Fin n → Fin 2) k = 0 then (0 : ℝ) else -2)
          else (if (Pi.single j (1 : Fin 2) : Fin n → Fin 2) k = 0 then 2 else 0)) =
        ∏ k ∈ Finset.univ.erase j, (2 : ℝ) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hkj := Finset.ne_of_mem_erase hk
      rw [if_neg hkj, Pi.single_eq_of_ne hkj, if_pos rfl]
    rw [this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact j.elim0)
    have : (1 : Fin 2) ≠ 0 := by decide
    rw [if_neg this]
    have e : n = (n - 1) + 1 := by omega
    conv_rhs => rw [e, pow_succ]
    ring
  · apply Finset.prod_eq_zero_iff.mpr
    by_cases hj : v j = 0
    · exact ⟨j, Finset.mem_univ j, by rw [if_pos rfl, if_pos hj]⟩
    · obtain ⟨k, hk, hvk⟩ : ∃ k, k ≠ j ∧ v k ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hv
        funext k
        by_cases hkj : k = j
        · subst hkj
          rw [Pi.single_eq_same]
          rcases Fin.exists_fin_two.mp ⟨v k, rfl⟩ with h | h
          · exact absurd h hj
          · exact h
        · rw [Pi.single_eq_of_ne hkj]
          exact hcon k hkj
      exact ⟨k, Finset.mem_univ k, by rw [if_neg hk, if_neg hvk]⟩

private lemma trace_mon_Jat' {n : ℕ} (j : Fin n) (v : Fin n → Fin 2) :
    (Matrix.of (fun x y : Fin n → Fin 2 => ∏ k, (J2 ^ (v k : ℕ)) (x k) (y k)) * Jat j).trace =
      if v = Pi.single j 1 then -(2 : ℝ) ^ n else 0 :=
  trace_mon_Jat j v

private lemma wt_single {n : ℕ} (j : Fin n) :
    (∑ k, ((Pi.single j (1 : Fin 2) : Fin n → Fin 2) k : ℕ)) = 1 := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

private lemma trace_Ibar_Jat (n : ℕ) (hn : 1 ≤ n) (j : Fin n) : (Ibar n * Jat j).trace = 0 := by
  rw [(proposition_B_4 n hn).1, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro v hv
  rw [Matrix.smul_mul, Matrix.trace_smul, trace_mon_Jat']
  have hne : v ≠ Pi.single j 1 := by
    intro hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hvj, wt_single] at hv
    exact (Nat.not_even_one) hv
  rw [if_neg hne, smul_zero]

private lemma trace_Jbar_Jat (n : ℕ) (hn : 1 ≤ n) (j : Fin n) : (Jbar n * Jat j).trace = -2 := by
  rw [(proposition_B_4 n hn).2, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_eq_single (Pi.single j 1)]
  · rw [Matrix.smul_mul, Matrix.trace_smul, trace_mon_Jat', if_pos rfl, wt_single, smul_eq_mul]
    have h2 : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    simp only [Nat.sub_self, Nat.zero_div, pow_zero, mul_one]
    rw [h2]
    field_simp
  · intro v _ hv
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_mon_Jat', if_neg hv, smul_zero]
  · intro hmem
    exfalso
    apply hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wt_single]
    exact odd_one

/-! ### Symmetry and traces of `Ī⁽ⁿ⁾`, `J̄⁽ⁿ⁾` -/

private lemma base_props :
    (Ibar 1).trace = 2 ∧ (Jbar 1).trace = 0 := by
  have hI : Ibar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => I2 (x 0) (y 0) := rfl
  have hJ : Jbar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => J2 (x 0) (y 0) := rfl
  have J2_diag : ∀ b : Fin 2, J2 b b = 0 := by intro b; fin_cases b <;> simp [J2]
  refine ⟨?_, ?_⟩
  · simp only [hI, Matrix.trace, Matrix.diag, Matrix.of_apply, I2, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  · simp only [hJ, Matrix.trace, Matrix.diag, Matrix.of_apply, J2_diag, Finset.sum_const_zero]

private lemma trace_reindex_self {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  exact Equiv.sum_comp e.symm (fun i => M i i)

private lemma ibar_traces (n : ℕ) (hn : 1 ≤ n) : (Ibar n).trace = 2 ∧ (Jbar n).trace = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact base_props
  | succ n hn ih =>
    obtain ⟨hItr, hJtr⟩ := ih
    obtain ⟨hItr1, hJtr1⟩ := base_props
    obtain ⟨hI, hJ⟩ := corollary_B_6 n 1 hn le_rfl
    refine ⟨?_, ?_⟩
    · rw [hI, trace_reindex_self, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_kronecker,
        Matrix.trace_kronecker, hItr, hJtr, hItr1, hJtr1, smul_eq_mul]
      norm_num
    · rw [hJ, trace_reindex_self, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
        Matrix.trace_kronecker, hItr, hJtr, hItr1, hJtr1, smul_eq_mul]
      norm_num

/-! ### The relocalised map -/

private lemma ptrPhase_kron {n : ℕ} {ι : Type*} (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ)
    (Q : Matrix ι ι ℝ) : ptrPhase (P ⊗ₖ Q) = P.trace • Q := by
  ext a b
  simp [ptrPhase, Matrix.kroneckerMap_apply, Matrix.trace, Finset.sum_mul]

private lemma ptrPhase_add {n : ℕ} {ι : Type*}
    (X Y : Matrix ((Fin n → Fin 2) × ι) ((Fin n → Fin 2) × ι) ℝ) :
    ptrPhase (X + Y) = ptrPhase X + ptrPhase Y := by
  ext a b
  simp [ptrPhase, Finset.sum_add_distrib]

private lemma ptrPhase_smul {n : ℕ} {ι : Type*} (c : ℝ)
    (X : Matrix ((Fin n → Fin 2) × ι) ((Fin n → Fin 2) × ι) ℝ) :
    ptrPhase (c • X) = c • ptrPhase X := by
  ext a b
  simp [ptrPhase, Finset.mul_sum]

/-- `Γ̄'` on rectangular matrices: `1 ⊗ Re B + J_j ⊗ Im B`. -/
private noncomputable def Gr {n : ℕ} (j : Fin n) {α β : Type*} (B : Matrix α β ℂ) :
    Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × β) ℝ :=
  (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ) ⊗ₖ B.map Complex.re + Jat j ⊗ₖ B.map Complex.im

private lemma reloc_nGamma (n : ℕ) (hn : 1 ≤ n) (j : Fin n) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι ℂ) : reloc n j (nGamma n B) = Gr j B := by
  obtain ⟨⟨hI2, hJ2, hJI, hIJ⟩, -⟩ := proposition_B_3 n hn
  obtain ⟨hItr, hJtr⟩ := ibar_traces n hn
  have hJJ : Jbar n * Jbar n = -Ibar n := by rw [hJ2, neg_neg]
  unfold reloc nGamma Gr
  simp only [Matrix.smul_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← hI2, ← hIJ, ← hJI, hJJ, ptrPhase_smul, ptrPhase_add, ptrPhase_kron, Matrix.trace_neg,
    hItr, hJtr]
  congr 1
  · congr 1
    ext a b
    simp
  · congr 1
    ext a b
    simp

private lemma map_re_mul {α β γ : Type*} [Fintype β] (B : Matrix α β ℂ) (C : Matrix β γ ℂ) :
    (B * C).map Complex.re = B.map Complex.re * C.map Complex.re - B.map Complex.im * C.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]

private lemma map_im_mul {α β γ : Type*} [Fintype β] (B : Matrix α β ℂ) (C : Matrix β γ ℂ) :
    (B * C).map Complex.im = B.map Complex.re * C.map Complex.im + B.map Complex.im * C.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]

private lemma Gr_mul {n : ℕ} (j : Fin n) {α β γ : Type*} [Fintype β]
    (B : Matrix α β ℂ) (C : Matrix β γ ℂ) : Gr j (B * C) = Gr j B * Gr j C := by
  unfold Gr
  rw [map_re_mul, map_im_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Jat_sq,
    kron_sub, Matrix.kronecker_add, neg_kron]
  abel

private lemma Gr_conjTranspose {n : ℕ} (j : Fin n) {α β : Type*} (B : Matrix α β ℂ) :
    Gr j Bᴴ = (Gr j B)ᵀ := by
  have hJs : ∀ x y, Jat j y x = -Jat j x y := fun x y => by
    rw [← Matrix.transpose_apply (Jat j) x y, Jat_T, Matrix.neg_apply]
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Gr, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, hJs x y, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem solution (n : ℕ) (hn : 1 ≤ n) (j : Fin n) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (A B : Matrix ι ι ℂ) (a b : ℝ),
      reloc n j (nGamma n (a • A + b • B)) = a • reloc n j (nGamma n A) + b • reloc n j (nGamma n B)) ∧
    (∀ A B : Matrix ι ι ℂ,
      reloc n j (nGamma n (A * B)) = reloc n j (nGamma n A) * reloc n j (nGamma n B)) ∧
    (∀ A : Matrix ι ι ℂ, reloc n j (nGamma n Aᴴ) = (reloc n j (nGamma n A))ᵀ) ∧
    (∀ A : Matrix ι ι ℂ, A.PosSemidef → (reloc n j (nGamma n A)).PosSemidef) ∧
    reloc n j (nGamma n (1 : Matrix ι ι ℂ)) = 1 ∧
    (∀ A B : Matrix ι ι ℂ,
      (nGamma n A * nGamma n B).trace = (nGamma n A * reloc n j (nGamma n B)).trace) := by
  simp only [reloc_nGamma n hn j]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B a b
    ext ⟨x, i⟩ ⟨y, k⟩
    simp only [Gr, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.map_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  · intro A B
    exact Gr_mul j A B
  · intro A
    exact Gr_conjTranspose j A
  · intro A hA
    obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
    let B : Matrix (Fin m) ι ℂ := Matrix.of fun i k => star (v i k)
    have hAB : A = Bᴴ * B := by
      rw [hv]
      ext k l
      simp [B, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]
    rw [hAB, Gr_mul, Gr_conjTranspose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · ext ⟨x, i⟩ ⟨y, k⟩
    simp only [Gr, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Matrix.one_apply]
    by_cases h1 : x = y <;> by_cases h2 : i = k <;> simp [h1, h2]
  · intro A B
    obtain ⟨⟨hI2, hJ2, hJI, hIJ⟩, -⟩ := proposition_B_3 n hn
    obtain ⟨hItr, hJtr⟩ := ibar_traces n hn
    have hJJ : Jbar n * Jbar n = -Ibar n := by rw [hJ2, neg_neg]
    unfold nGamma Gr
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.trace_add,
      Matrix.trace_kronecker, Matrix.mul_one, ← hI2, ← hIJ, ← hJI, hJJ, Matrix.trace_neg,
      hItr, hJtr, trace_Ibar_Jat n hn j, trace_Jbar_Jat n hn j]
