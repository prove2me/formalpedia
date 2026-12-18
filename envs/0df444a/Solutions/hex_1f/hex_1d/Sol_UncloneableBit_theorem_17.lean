-- Prove2me | solution 1 for UncloneableBit.theorem_17
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:11:04.790699+00:00
-- url     : https://prove2.me/submissions/700a9807-c40c-428a-a012-945ad647e0f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning
import Definitions.hex_fc.hex_66.Def_UncloneableBit_MoE
import Theorems.hex_4a.hex_35.Thm_UncloneableBit_theorem_12
import Theorems.hex_c3.hex_d1.Thm_UncloneableBit_theorem_16

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit

namespace W63T17

section TensorRep

variable {A : Type} [Fintype A] [DecidableEq A]

theorem tensorRepMat_mul (m n : ℕ) (U V : Matrix A A ℂ) :
    tensorRepMat m n (U * V) = tensorRepMat m n U * tensorRepMat m n V := by
  ext p r
  simp only [tensorRepMat, Matrix.mul_apply, Fintype.sum_prod_type, star_sum, star_mul']
  rw [Finset.prod_univ_sum, Finset.prod_univ_sum, Fintype.piFinset_univ, Fintype.piFinset_univ,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun q1 _ => Finset.sum_congr rfl (fun q2 _ => ?_))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem tensorRepMat_one (m n : ℕ) : tensorRepMat m n (1 : Matrix A A ℂ) = 1 := by
  ext p q
  simp only [tensorRepMat, Matrix.one_apply]
  by_cases h : p = q
  · subst h
    simp
  · rw [if_neg h]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      obtain ⟨j, hj⟩ : ∃ j, p.2 j ≠ q.2 j := by
        by_contra hc
        push Not at hc
        exact h2 (funext hc)
      have : ∏ j, star (if p.2 j = q.2 j then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj, star_zero])
      rw [this, mul_zero]
    · obtain ⟨i, hi⟩ : ∃ i, p.1 i ≠ q.1 i := by
        by_contra hc
        push Not at hc
        exact h1 (funext hc)
      have : ∏ i, (if p.1 i = q.1 i then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])
      rw [this, zero_mul]

theorem tensorRepMat_star (m n : ℕ) (U : Matrix A A ℂ) :
    star (tensorRepMat m n U) = tensorRepMat m n (star U) := by
  ext p q
  simp only [tensorRepMat, Matrix.star_apply, star_mul', star_prod, star_star]

theorem tensorRepMat_mem_unitary (m n : ℕ) (U : Matrix.unitaryGroup A ℂ) :
    tensorRepMat m n (U : Matrix A A ℂ) ∈ Matrix.unitaryGroup ((Fin m → A) × (Fin n → A)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, tensorRepMat_star, ← tensorRepMat_mul]
  have h := U.2
  rw [Matrix.mem_unitaryGroup_iff] at h
  rw [h, tensorRepMat_one]

theorem continuous_tensorRep (m n : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup A ℂ => tensorRepMat m n (U : Matrix A A ℂ)) := by
  have hent : ∀ a b : A, Continuous (fun U : Matrix.unitaryGroup A ℂ => (U : Matrix A A ℂ) a b) :=
    fun a b => (continuous_apply_apply a b).comp continuous_subtype_val
  refine continuous_pi (fun p => continuous_pi (fun q => ?_))
  simp only [tensorRepMat]
  refine Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ (fun i _ => hent _ _)
  · exact continuous_finsetProd _ (fun j _ => continuous_star.comp (hent _ _))

/-- The representation `U ↦ U^{⊗m} ⊗ Ū^{⊗n}` transported to `Fin c` along `e`. -/
noncomputable def repFin (m n c : ℕ) (e : ((Fin m → A) × (Fin n → A)) ≃ Fin c) :
    Matrix.unitaryGroup A ℂ → Matrix (Fin c) (Fin c) ℂ :=
  fun U => (tensorRepMat m n (U : Matrix A A ℂ)).submatrix e.symm e.symm

theorem repFin_isUnitaryRep (m n c : ℕ) (e : ((Fin m → A) × (Fin n → A)) ≃ Fin c) :
    IsUnitaryRep (repFin m n c e) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := continuous_tensorRep (A := A) m n
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    exact (continuous_apply_apply (e.symm i) (e.symm j)).comp h
  · intro U V
    show (tensorRepMat m n ((U : Matrix A A ℂ) * (V : Matrix A A ℂ))).submatrix e.symm e.symm = _
    rw [tensorRepMat_mul]
    exact (Matrix.submatrix_mul_equiv _ _ _ e.symm _).symm
  · intro U
    simp only [repFin]
    have h := tensorRepMat_mem_unitary m n U
    rw [Matrix.mem_unitaryGroup_iff] at h ⊢
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, ← Matrix.star_eq_conjTranspose,
      Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

end TensorRep

section Duality

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]

/-- The (unnormalized) Choi matrix of `Φ` with the input register first:
`(a, w), (a', w') ↦ Φ(E_{aa'})_{w w'}`. -/
def choi0 (Φ : MatrixMap A W ℂ) : Matrix (A × W) (A × W) ℂ :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

theorem transpose_eq_sum (X : Matrix A A ℂ) :
    Xᵀ = ∑ a, ∑ a', X a a' • Matrix.single a' a (1 : ℂ) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [hb]
  · simp

theorem trace_kron_choi0 (Φ : MatrixMap A W ℂ) (X : Matrix A A ℂ) (Y : Matrix W W ℂ) :
    ((X ⊗ₖ Y) * choi0 Φ).trace = (Y * Φ Xᵀ).trace := by
  rw [transpose_eq_sum]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply, choi0,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun w _ =>
    Finset.sum_congr rfl (fun w' _ => ?_)))
  ring

end Duality

section Strategy

theorem trace_submatrix_equiv' {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ κ ℂ) (E : ι ≃ κ) :
    (M.submatrix E E).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp E (fun j => M j j)

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]

theorem choi0_eq_submatrix (Φ : MatrixMap A W ℂ) :
    choi0 Φ = (MatrixMap.choi_matrix Φ).submatrix Prod.swap Prod.swap := by
  ext p q
  rfl

theorem choi0_posSemidef (Φ : MatrixMap A W ℂ) (hΦ : Φ.IsCompletelyPositive) :
    (choi0 Φ).PosSemidef := by
  rw [choi0_eq_submatrix]
  exact ((MatrixMap.choi_PSD_iff_CP_map Φ).mp hΦ).submatrix _

theorem choi0_trace (Φ : MatrixMap A W ℂ) (hΦ : Φ.IsTracePreserving) :
    (choi0 Φ).trace = Fintype.card A := by
  simp only [Matrix.trace, Matrix.diag, choi0, Fintype.sum_prod_type]
  have h : ∀ a : A, ∑ w, Φ (Matrix.single a a 1) w w = 1 := by
    intro a
    have := hΦ (Matrix.single a a 1)
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this]
    simp [Matrix.single_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Strategy

section Dual

/-- Bob's (and Charlie's) register `(ℂ^d)^{⊗m} ⊗ (ℂ^d)^{⊗m}` in Theorem 12. -/
abbrev Bt (k m : ℕ) := (Fin m → Fin 2 × Fin k) × (Fin m → Fin 2 × Fin k)

/-- Transporting Charlie's register to `Fin c`. -/
noncomputable abbrev eC (k m : ℕ) : Bt k m ≃ Fin (Fintype.card (Bt k m)) := Fintype.equivFin (Bt k m)

noncomputable abbrev EE (k m : ℕ) :
    (Fin 2 × Fin k) × (Bt k m × Fin (Fintype.card (Bt k m))) ≃ (Fin 2 × Fin k) × (Bt k m × Bt k m) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (eC k m).symm)

theorem abit_transpose (k : ℕ) (x : Fin 2) : (Abit k x)ᵀ = Abit k x := by
  ext p q
  simp only [Matrix.transpose_apply, Abit]
  exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩ rfl rfl

theorem am_transpose (k : ℕ) (U : Matrix.unitaryGroup (Fin 2 × Fin k) ℂ) (x : Fin 2) :
    ((haarGame k).Am U x)ᵀ =
      (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) * Abit k x *
        star (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) := by
  show (((U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ).map star * Abit k x *
    (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)ᵀ))ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, abit_transpose,
    Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc]
  rfl

noncomputable def dualStrategy (k m : ℕ) (hk : 1 ≤ k)
    (att : CloningAttack (haarQECM k) (Bt k m) (Bt k m)) :
    MoEStrategy (haarGame k) (Bt k m) (Fin (Fintype.card (Bt k m))) where
  Bm := att.Bm
  Cm := fun U x => (att.Cm U x).submatrix (eC k m).symm (eC k m).symm
  ρ := (1 / (2 * k : ℂ)) • (choi0 att.Φ).submatrix (EE k m) (EE k m)
  povmB := att.povmB
  povmC := fun U => by
    refine ⟨fun x => ((att.povmC U).1 x).submatrix _, ?_⟩
    have h := (att.povmC U).2
    have : (∑ x, (att.Cm U x).submatrix (eC k m).symm (eC k m).symm) =
        (∑ x, att.Cm U x).submatrix (eC k m).symm (eC k m).symm := by
      ext i j
      simp [Matrix.sum_apply]
    rw [this, h, Matrix.submatrix_one_equiv]
  measB := att.measB
  measC := fun x i j => att.measC x ((eC k m).symm i) ((eC k m).symm j)
  state := by
    refine ⟨?_, ?_⟩
    · refine ((choi0_posSemidef att.Φ att.channel.1).submatrix _).smul ?_
      have : (1 / (2 * k : ℂ)) = ((1 / (2 * k : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Complex.zero_le_real.mpr (by positivity)
    · rw [Matrix.trace_smul, trace_submatrix_equiv', choi0_trace att.Φ att.channel.2]
      simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      push_cast
      field_simp

end Dual

section DualValue

theorem winProb_dual (k m : ℕ) (hk : 1 ≤ k) (att : CloningAttack (haarQECM k) (Bt k m) (Bt k m)) :
    winProb (dualStrategy k m hk att) = successProb att := by
  simp only [winProb, successProb]
  show ∫ U, _ ∂(haarU (Fin 2 × Fin k)) = ∫ U, _ ∂(haarU (Fin 2 × Fin k))
  congr 1
  funext U
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  set X := (haarGame k).Am U x with hX
  set Y := att.Bm U x with hY
  set Z := att.Cm U x with hZ
  have hkron : X ⊗ₖ (Y ⊗ₖ Z.submatrix (eC k m).symm (eC k m).symm) =
      (X ⊗ₖ (Y ⊗ₖ Z)).submatrix (EE k m) (EE k m) := by
    ext p q
    rfl
  have hL : ((X ⊗ₖ ((dualStrategy k m hk att).Bm U x ⊗ₖ (dualStrategy k m hk att).Cm U x)) *
      (dualStrategy k m hk att).ρ).trace = (1 / (2 * k : ℂ)) * ((Y ⊗ₖ Z) * att.Φ Xᵀ).trace := by
    show ((X ⊗ₖ (Y ⊗ₖ Z.submatrix (eC k m).symm (eC k m).symm)) *
      ((1 / (2 * k : ℂ)) • (choi0 att.Φ).submatrix (EE k m) (EE k m))).trace = _
    rw [hkron, Matrix.mul_smul, Matrix.submatrix_mul_equiv, Matrix.trace_smul,
      trace_submatrix_equiv', trace_kron_choi0, smul_eq_mul]
  have hR : ((Y ⊗ₖ Z) * att.Φ ((haarQECM k).σ U x)).trace =
      (1 / (k : ℂ)) * ((Y ⊗ₖ Z) * att.Φ Xᵀ).trace := by
    have hσ : (haarQECM k).σ U x = (1 / (k : ℂ)) • Xᵀ := by
      rw [hX, am_transpose]
      show (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) * sigma k x *
        star (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) = _
      simp only [sigma, Matrix.mul_smul, Matrix.smul_mul]
    rw [hσ, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hL, hR]
  have e1 : (1 / (2 * k : ℂ)) = ((1 / (2 * k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 / (k : ℂ)) = ((1 / (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Fintype.card_fin]
  push_cast
  ring

theorem dual_bound (k m : ℕ) (hk : 1 ≤ k) (att : CloningAttack (haarQECM k) (Bt k m) (Bt k m))
    (hinv : att.IsInvariantWith (tensorRep (Fin 2 × Fin k) m m) (tensorRep (Fin 2 × Fin k) m m)) :
    successProb att ≤ 1 / 2 + 2 * ((m + m + 1 : ℕ) : ℝ) ^ 2 / ((2 * k : ℕ) : ℝ) := by
  rw [← winProb_dual k m hk att]
  refine theorem_16 k hk m m _ (dualStrategy k m hk att) (repFin m m _ (eC k m))
    (repFin_isUnitaryRep _ _ _ _) ?_
  intro U x
  refine ⟨(hinv U x).1, ?_⟩
  show (att.Cm U x).submatrix (eC k m).symm (eC k m).symm =
    repFin m m _ (eC k m) U * (att.Cm 1 x).submatrix (eC k m).symm (eC k m).symm *
      star (repFin m m _ (eC k m) U)
  rw [(hinv U x).2]
  simp only [repFin, tensorRep, Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end DualValue

section Bound

theorem trace_mul_psd_re_nonneg {n : Type} [Fintype n] [DecidableEq n] {P R : Matrix n n ℂ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) : 0 ≤ (P * R).trace.re := by
  rw [hR.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
  set V : Matrix n n ℂ := (hR.1.eigenvectorUnitary : Matrix n n ℂ)
  have h1 : P * (V * diagonal (RCLike.ofReal ∘ hR.1.eigenvalues) * star V) =
      (P * V) * diagonal (RCLike.ofReal ∘ hR.1.eigenvalues) * star V := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
  have hM : (star V * P * V).PosSemidef := by
    have := hP.conjTranspose_mul_mul_same V
    simpa [Matrix.star_eq_conjTranspose] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have hd := hM.diag_nonneg (i := i)
  have hev : 0 ≤ hR.1.eigenvalues i := hR.eigenvalues_nonneg i
  rw [Complex.nonneg_iff] at hd
  simp only [Function.comp_apply, Complex.mul_re]
  have e1 : (RCLike.ofReal (hR.1.eigenvalues i) : ℂ) = ((hR.1.eigenvalues i : ℝ) : ℂ) := rfl
  rw [e1, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg hd.1 hev

theorem abit_eq_diagonal (k : ℕ) (x : Fin 2) :
    Abit k x = diagonal (fun p : Fin 2 × Fin k => if p.1 = x then (1 : ℂ) else 0) := by
  ext p q
  simp only [Abit, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [if_neg hpq]
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hpq (Prod.ext (h1.trans h2.symm) h3)

theorem abit_psd (k : ℕ) (x : Fin 2) : (Abit k x).PosSemidef := by
  rw [abit_eq_diagonal]
  refine Matrix.PosSemidef.diagonal (fun p => ?_)
  split_ifs
  · exact zero_le_one
  · exact le_refl 0

theorem sigma_psd (k : ℕ) (x : Fin 2) : (sigma k x).PosSemidef := by
  refine (abit_psd k x).smul ?_
  have : (1 / (k : ℂ)) = ((1 / (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact Complex.zero_le_real.mpr (by positivity)

theorem conj_psd {n : Type} [Fintype n] (V M : Matrix n n ℂ) (hM : M.PosSemidef) :
    (V * M * star V).PosSemidef := by
  rw [Matrix.star_eq_conjTranspose]
  exact hM.mul_mul_conjTranspose_same V

theorem sigma_conj_psd (k : ℕ) (U : Matrix.unitaryGroup (Fin 2 × Fin k) ℂ) (x : Fin 2) :
    ((haarQECM k).σ U x).PosSemidef :=
  conj_psd _ _ (sigma_psd k x)

theorem sigma_conj_trace (k : ℕ) (hk : 1 ≤ k) (U : Matrix.unitaryGroup (Fin 2 × Fin k) ℂ)
    (x : Fin 2) : ((haarQECM k).σ U x).trace = 1 := by
  show ((U : Matrix _ _ ℂ) * sigma k x * star (U : Matrix _ _ ℂ)).trace = 1
  rw [Matrix.trace_mul_cycle]
  have hu : star (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) * (U : Matrix _ _ ℂ) = 1 := by
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff'] at h
    exact h
  rw [hu, Matrix.one_mul, sigma, Matrix.trace_smul, abit_eq_diagonal, Matrix.trace_diagonal]
  simp only [Fintype.sum_prod_type, smul_eq_mul]
  rw [Fin.sum_univ_two]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  fin_cases x <;> simp [hk']

theorem one_sub_kron_psd {b c : ℕ} (B B' : Matrix (Fin b) (Fin b) ℂ) (C C' : Matrix (Fin c) (Fin c) ℂ)
    (hB : B.PosSemidef) (hB' : B'.PosSemidef) (hBB : B + B' = 1)
    (hC : C.PosSemidef) (hC' : C'.PosSemidef) (hCC : C + C' = 1) :
    (1 - B ⊗ₖ C).PosSemidef := by
  have e : (1 : Matrix (Fin b × Fin c) (Fin b × Fin c) ℂ) - B ⊗ₖ C = B' ⊗ₖ 1 + B ⊗ₖ C' := by
    have hB1 : B' = 1 - B := by rw [← hBB]; abel
    have hC1 : C' = 1 - C := by rw [← hCC]; abel
    rw [hB1, hC1]
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.ext_iff]
    split_ifs <;> simp_all <;> ring
  rw [e]
  exact (hB'.kronecker Matrix.PosSemidef.one).add (hB.kronecker hC')

theorem successProb_le_one (k : ℕ) (hk : 1 ≤ k) {b c : ℕ}
    (att : CloningAttack (haarQECM k) (Fin b) (Fin c)) : successProb att ≤ 1 := by
  unfold successProb
  have hterm : ∀ U x, ((att.Bm U x ⊗ₖ att.Cm U x) * att.Φ ((haarQECM k).σ U x)).trace.re ≤ 1 := by
    intro U x
    have hR : (att.Φ ((haarQECM k).σ U x)).PosSemidef :=
      att.channel.1.IsPositive (sigma_conj_psd k U x)
    have htrR : (att.Φ ((haarQECM k).σ U x)).trace = 1 := by
      rw [att.channel.2, sigma_conj_trace k hk U x]
    have hPB := att.povmB U
    have hPC := att.povmC U
    have hP : (1 - att.Bm U x ⊗ₖ att.Cm U x).PosSemidef := by
      fin_cases x
      · refine one_sub_kron_psd _ (att.Bm U 1) _ (att.Cm U 1) (hPB.1 0) (hPB.1 1) ?_ (hPC.1 0)
          (hPC.1 1) ?_
        · simpa [Fin.sum_univ_two] using hPB.2
        · simpa [Fin.sum_univ_two] using hPC.2
      · refine one_sub_kron_psd _ (att.Bm U 0) _ (att.Cm U 0) (hPB.1 1) (hPB.1 0) ?_ (hPC.1 1)
          (hPC.1 0) ?_
        · rw [add_comm]; simpa [Fin.sum_univ_two] using hPB.2
        · rw [add_comm]; simpa [Fin.sum_univ_two] using hPC.2
    have h := trace_mul_psd_re_nonneg hP hR
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, htrR] at h
    simp only [Complex.one_re] at h
    linarith
  have hpt : ∀ U, (1 / (Fintype.card (Fin 2) : ℝ)) *
      ∑ x, ((att.Bm U x ⊗ₖ att.Cm U x) * att.Φ ((haarQECM k).σ U x)).trace.re ≤ 1 := by
    intro U
    rw [Fintype.card_fin, Fin.sum_univ_two]
    have h0 := hterm U 0
    have h1 := hterm U 1
    linarith
  by_cases hint : Integrable (fun U => (1 / (Fintype.card (Fin 2) : ℝ)) *
      ∑ x, ((att.Bm U x ⊗ₖ att.Cm U x) * att.Φ ((haarQECM k).σ U x)).trace.re) (haarQECM k).μ
  · have : IsProbabilityMeasure (haarQECM k).μ := instProbHaarU (Fin 2 × Fin k)
    calc _ ≤ ∫ _, (1 : ℝ) ∂(haarQECM k).μ := integral_mono hint (integrable_const 1) hpt
      _ = 1 := by simp
  · rw [integral_undef hint]
    norm_num

end Bound

end W63T17

open W63T17 in
/-- Theorem 17 (Security), arXiv:2603.08916v2, p. 16. -/
theorem solution :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ (b c : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin c)),
      successProb att ≤ 1 / 2 + C * ((2 * k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h12⟩ := theorem_12
  refine ⟨C₁ + 2 * (2 * C₂ + 1) ^ 2, fun k hk b c att => ?_⟩
  obtain ⟨m, hm, att', hinv, hval⟩ := h12 k hk
  have hdual := dual_bound k m hk att' hinv
  have hbdd : BddAbove {p : ℝ | ∃ (b c : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin c)),
      successProb att = p} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b', c', att'', rfl⟩
    exact successProb_le_one k hk att''
  have hle : successProb att ≤ cloningValue (haarQECM k) := le_csSup hbdd ⟨b, c, att, rfl⟩
  set t : ℝ := ((2 * k : ℕ) : ℝ) with ht
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact_mod_cast (by omega : 1 ≤ 2 * k)
  have htpos : 0 < t := by linarith
  have hq : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  have hm' : 2 * (m : ℝ) + 1 ≤ (2 * C₂ + 1) * t ^ (1 / 4 : ℝ) := by nlinarith
  have hsq : ((m + m + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * C₂ + 1) ^ 2 * t ^ (1 / 2 : ℝ) := by
    have h1 : ((m + m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [h1]
    have h2 : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
      norm_num
    calc (2 * (m : ℝ) + 1) ^ 2 ≤ ((2 * C₂ + 1) * t ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm' 2
      _ = (2 * C₂ + 1) ^ 2 * t ^ (1 / 2 : ℝ) := by rw [mul_pow, h2]
  have hdiv : 2 * ((m + m + 1 : ℕ) : ℝ) ^ 2 / t ≤ 2 * (2 * C₂ + 1) ^ 2 * t ^ (-(1 / 8 : ℝ)) := by
    have h3 : t ^ (1 / 2 : ℝ) / t = t ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add htpos]
      norm_num
    have h4 : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    calc 2 * ((m + m + 1 : ℕ) : ℝ) ^ 2 / t ≤ 2 * ((2 * C₂ + 1) ^ 2 * t ^ (1 / 2 : ℝ)) / t := by
          apply div_le_div_of_nonneg_right _ htpos.le
          linarith
      _ = 2 * (2 * C₂ + 1) ^ 2 * (t ^ (1 / 2 : ℝ) / t) := by ring
      _ = 2 * (2 * C₂ + 1) ^ 2 * t ^ (-(1 / 2 : ℝ)) := by rw [h3]
      _ ≤ 2 * (2 * C₂ + 1) ^ 2 * t ^ (-(1 / 8 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left h4
          positivity
  have hx : 0 < t ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos htpos _
  calc successProb att ≤ cloningValue (haarQECM k) := hle
    _ ≤ successProb att' + C₁ * t ^ (-(1 / 8 : ℝ)) := by linarith
    _ ≤ 1 / 2 + 2 * ((m + m + 1 : ℕ) : ℝ) ^ 2 / t + C₁ * t ^ (-(1 / 8 : ℝ)) := by linarith
    _ ≤ 1 / 2 + (C₁ + 2 * (2 * C₂ + 1) ^ 2) * t ^ (-(1 / 8 : ℝ)) := by nlinarith
