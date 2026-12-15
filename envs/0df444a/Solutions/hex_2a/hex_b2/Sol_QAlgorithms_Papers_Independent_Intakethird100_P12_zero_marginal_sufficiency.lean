-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P12.zero_marginal_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:47:31.558193+00:00
-- url     : https://prove2.me/submissions/75943534-0903-4acb-811f-002d218cdd78

import Definitions.hex_db.hex_1c.Def_QAlgorithms_Papers_Independent_Intakethird100_P12
open scoped ComplexConjugate ComplexOrder Matrix
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P12

namespace P12Aux

lemma herm_bound {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ c : ℝ, 0 < c ∧ ((c : ℂ) • (1 : Matrix n n ℂ) + H).PosSemidef ∧
      ((c : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef := by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := by
    have := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).2
    simpa [hU] using this
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [← hU] at hspec
  set c : ℝ := 1 + ∑ i, |hH.eigenvalues i| with hc
  have hcpos : 0 < c := by
    have : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hbd : ∀ i, |hH.eigenvalues i| ≤ c := by
    intro i
    have : |hH.eigenvalues i| ≤ ∑ j, |hH.eigenvalues j| :=
      Finset.single_le_sum (f := fun j => |hH.eigenvalues j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨c, hcpos, ?_, ?_⟩
  · have : (c : ℂ) • (1 : Matrix n n ℂ) + H =
        U * Matrix.diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      have h1 : (c : ℂ) • (1 : Matrix n n ℂ) = U * ((c : ℂ) • (1 : Matrix n n ℂ)) * star U := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [this]
    have hd : (Matrix.diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have := hbd i
      have := neg_abs_le (hH.eigenvalues i)
      exact_mod_cast (by linarith : (0:ℝ) ≤ c + hH.eigenvalues i)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have : (c : ℂ) • (1 : Matrix n n ℂ) - H =
        U * Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      have h1 : (c : ℂ) • (1 : Matrix n n ℂ) = U * ((c : ℂ) • (1 : Matrix n n ℂ)) * star U := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [this]
    have hd : (Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have := hbd i
      have := le_abs_self (hH.eigenvalues i)
      exact_mod_cast (by linarith : (0:ℝ) ≤ c - hH.eigenvalues i)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this


lemma exists_whiten {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (hK : K.PosDef) :
    ∃ W : Matrix n n ℂ, IsUnit W ∧ Wᴴ * K * W = 1 := by
  set U := (hK.1.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := by
    have := (Unitary.mem_iff.mp hK.1.eigenvectorUnitary.2).2
    simpa [hU] using this
  have hUU' : star U * U = 1 := by
    have := (Unitary.mem_iff.mp hK.1.eigenvectorUnitary.2).1
    simpa [hU] using this
  have hspec := hK.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [← hU] at hspec
  have hpos := hK.eigenvalues_pos
  set d : n → ℂ := fun i => (((Real.sqrt (hK.1.eigenvalues i))⁻¹ : ℝ) : ℂ) with hd
  refine ⟨U * Matrix.diagonal d, ?_, ?_⟩
  · have h1 : IsUnit U := by
      refine ⟨⟨U, star U, hUU, hUU'⟩, rfl⟩
    have h2 : IsUnit (Matrix.diagonal d) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro i
      simp only [hd]
      have := Real.sqrt_pos.mpr (hpos i)
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (inv_pos.mpr this).ne')
    exact h1.mul h2
  · have hKe : K = U * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      rfl
    have hc : Uᴴ = star U := rfl
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hc]
    have e1 : star U * K * U = Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) := by
      have hh := congrArg (fun M => star U * M * U) hKe
      refine hh.trans ?_
      calc star U * (U * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * star U) * U
          = (star U * U) * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU']; simp
    calc Matrix.diagonal (star d) * star U * K * (U * Matrix.diagonal d)
        = Matrix.diagonal (star d) * (star U * K * U) * Matrix.diagonal d := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [e1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          ext i
          have := Real.sqrt_pos.mpr (hpos i)
          have h3 := Real.mul_self_sqrt (hpos i).le
          simp only [hd, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
          have : ((Real.sqrt (hK.1.eigenvalues i))⁻¹ : ℝ) * (hK.1.eigenvalues i) * (Real.sqrt (hK.1.eigenvalues i))⁻¹ = 1 := by
            field_simp
            nlinarith [h3]
          exact_mod_cast this

lemma exists_pert {n : Type*} [Fintype n] [DecidableEq n] (K L : Matrix n n ℂ) (hK : K.PosDef)
    (hL : L.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (K + (t : ℂ) • L).PosSemidef ∧ (K - (t : ℂ) • L).PosSemidef := by
  obtain ⟨W, hW, hWK⟩ := exists_whiten K hK
  have hH : (Wᴴ * L * W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL.eq, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  obtain ⟨c, hc, hp, hm⟩ := herm_bound _ hH
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_, ?_⟩
  · have hu : (Wᴴ * (K + ((c⁻¹ : ℝ) : ℂ) • L) * W).PosSemidef := by
      have : Wᴴ * (K + ((c⁻¹ : ℝ) : ℂ) • L) * W = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) + Wᴴ * L * W) := by
        rw [Matrix.mul_add, Matrix.add_mul, hWK, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
        have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
          have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
          push_cast; field_simp
        rw [this, one_smul]
      rw [this]
      exact hp.smul (by exact_mod_cast (inv_pos.mpr hc).le)
    exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hW).mp (by simpa [Matrix.star_eq_conjTranspose] using hu)
  · have hu : (Wᴴ * (K - ((c⁻¹ : ℝ) : ℂ) • L) * W).PosSemidef := by
      have : Wᴴ * (K - ((c⁻¹ : ℝ) : ℂ) • L) * W = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) - Wᴴ * L * W) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hWK, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
        have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
          have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
          push_cast; field_simp
        rw [this, one_smul]
      rw [this]
      exact hm.smul (by exact_mod_cast (inv_pos.mpr hc).le)
    exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hW).mp (by simpa [Matrix.star_eq_conjTranspose] using hu)


lemma rankRow_eq {n k : ℕ} (h : k ≤ n) (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankRow h A = (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A).submatrix id (rankSplitEquiv h).symm := by
  ext i j
  simp only [rankRow, Matrix.submatrix_apply, id]
  rcases hj : (rankSplitEquiv h).symm j with l | l
  · simp [Matrix.fromCols, Matrix.one_apply, eq_comm]
  · simp [Matrix.fromCols]

lemma blk_eq {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h K A = (rankRow h A)ᴴ * K * rankRow h A := by
  rw [rankRow_eq, Matrix.conjTranspose_submatrix]
  have e1 : ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)ᴴ * K * (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)).submatrix
      (rankSplitEquiv h).symm (rankSplitEquiv h).symm =
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)ᴴ.submatrix (rankSplitEquiv h).symm id * K *
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A).submatrix id (rankSplitEquiv h).symm := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp
  rw [← e1]
  unfold rankBlockMatrix
  congr 1
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
  rw [Matrix.fromRows_mul, Matrix.mul_fromCols, ← Matrix.fromRows_fromCols_eq_fromBlocks]
  simp [Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]


lemma blk_add {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ) (t : ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (K + t • L) A = rankBlockMatrix h K A + t • rankBlockMatrix h L A := by
  rw [blk_eq, blk_eq, blk_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma blk_sub {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (K - L) A = rankBlockMatrix h K A - rankBlockMatrix h L A := by
  rw [blk_eq, blk_eq, blk_eq, Matrix.mul_sub, Matrix.sub_mul]

lemma blk_smul {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (t : ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (t • K) A = t • rankBlockMatrix h K A := by
  rw [blk_eq, blk_eq, Matrix.mul_smul, Matrix.smul_mul]

lemma blk_psd {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (hK : K.PosSemidef)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) : (rankBlockMatrix h K A).PosSemidef := by
  rw [blk_eq]
  exact hK.conjTranspose_mul_mul_same _

lemma blk_apply_ll {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (i j : Fin k) :
    rankBlockMatrix h K A (rankSplitEquiv h (Sum.inl i)) (rankSplitEquiv h (Sum.inl j)) = K i j := by
  simp [rankBlockMatrix, Matrix.submatrix]

lemma blk_eq_zero {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (h0 : rankBlockMatrix h K A = 0) : K = 0 := by
  ext i j
  have := blk_apply_ll h K A i j
  rw [h0] at this
  simpa using this.symm

lemma blk_inj {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (h0 : rankBlockMatrix h K A = rankBlockMatrix h L A) : K = L := by
  ext i j
  have := blk_apply_ll h K A i j
  rw [h0, blk_apply_ll] at this
  exact this.symm

/-- the coordinate change -/
def Phi {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) : Matrix (Fin (d1*d2)) (Fin (d1*d2)) ℂ :=
  permuteMatrix p (flatMatrix M)

lemma Phi_apply {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    Phi p M = M.submatrix (fun i => finProdFinEquiv.symm (p i)) (fun i => finProdFinEquiv.symm (p i)) := rfl

lemma Phi_add {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    Phi p (M + t • N) = Phi p M + t • Phi p N := by
  ext i j; simp [Phi_apply]

lemma Phi_sub {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    Phi p (M - N) = Phi p M - Phi p N := by
  ext i j; simp [Phi_apply]

lemma Phi_psd_iff {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) : (Phi p M).PosSemidef ↔ M.PosSemidef := by
  rw [Phi_apply]
  exact Matrix.posSemidef_submatrix_equiv (p.trans finProdFinEquiv.symm) 

lemma Phi_inj {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (h : Phi p M = Phi p N) : M = N := by
  ext a b
  have := congrFun (congrFun h (p.symm (finProdFinEquiv a))) (p.symm (finProdFinEquiv b))
  simpa only [Phi_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using this

lemma Phi_phys {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (L : Matrix (Fin k) (Fin k) ℂ) :
    Phi p (physicalPerturbation h p A L) = rankBlockMatrix h L A := by
  ext i j
  simp only [Phi_apply, physicalPerturbation, permuteMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

lemma traceRight_add {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    traceRight (M + t • N) = traceRight M + t • traceRight N := by
  ext i j; simp [traceRight, Finset.sum_add_distrib, Finset.mul_sum]

lemma traceLeft_add {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    traceLeft (M + t • N) = traceLeft M + t • traceLeft N := by
  ext i j; simp [traceLeft, Finset.sum_add_distrib, Finset.mul_sum]

lemma traceRight_sub {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    traceRight (M - N) = traceRight M - traceRight N := by
  ext i j; simp [traceRight, Finset.sum_sub_distrib]

lemma traceLeft_sub {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    traceLeft (M - N) = traceLeft M - traceLeft N := by
  ext i j; simp [traceLeft, Finset.sum_sub_distrib]

lemma trace_traceRight {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    (traceRight M).trace = M.trace := by
  simp [Matrix.trace, traceRight, Fintype.sum_prod_type]

lemma trace_traceLeft {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    (traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, traceLeft, Fintype.sum_prod_type, Matrix.diag_apply, Matrix.of_apply]
  exact Finset.sum_comm

end P12Aux

namespace P12Aux

lemma blk_apply {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (s s' : Fin k ⊕ Fin (n-k)) :
    rankBlockMatrix h K A (rankSplitEquiv h s) (rankSplitEquiv h s') =
      (Matrix.fromBlocks K (K*A) (A.conjTranspose*K) (A.conjTranspose*K*A)) s s' := by
  simp [rankBlockMatrix]

/-- kernel vector -/
def kvec {n k : ℕ} (h : k ≤ n) (A : Matrix (Fin k) (Fin (n-k)) ℂ) (y : Fin (n-k) → ℂ) : Fin n → ℂ :=
  fun j => Sum.elim (fun l => -(A.mulVec y) l) y ((rankSplitEquiv h).symm j)

lemma rankRow_kvec {n k : ℕ} (h : k ≤ n) (A : Matrix (Fin k) (Fin (n-k)) ℂ) (y : Fin (n-k) → ℂ) :
    (rankRow h A).mulVec (kvec h A y) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← (rankSplitEquiv h).sum_comp, Fintype.sum_sum_type]
  simp [rankRow, kvec, Matrix.mulVec, dotProduct]

lemma sum_rank {n k : ℕ} (h : k ≤ n) (f : Fin n → ℂ) :
    ∑ j, f j = ∑ l : Fin k, f (rankSplitEquiv h (Sum.inl l)) + ∑ m : Fin (n-k), f (rankSplitEquiv h (Sum.inr m)) := by
  rw [← (rankSplitEquiv h).sum_comp, Fintype.sum_sum_type]

lemma block_le {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (A : Matrix (Fin k) (Fin (n-k)) ℂ)
    (N' : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) (ha : 0 < a) (hN' : N'.PosSemidef)
    (hle : (rankBlockMatrix h K A - (a : ℂ) • N').PosSemidef) :
    ∃ P : Matrix (Fin k) (Fin k) ℂ, P.IsHermitian ∧ N' = rankBlockMatrix h P A := by
  set e := rankSplitEquiv h with he
  have hker : ∀ y, N'.mulVec (kvec h A y) = 0 := by
    intro y
    set v := kvec h A y with hv
    have hNv : (rankBlockMatrix h K A).mulVec v = 0 := by
      rw [blk_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rankRow_kvec]; simp
    have h1 : 0 ≤ star v ⬝ᵥ (rankBlockMatrix h K A - (a : ℂ) • N').mulVec v := hle.dotProduct_mulVec_nonneg v
    have h2 : 0 ≤ star v ⬝ᵥ N'.mulVec v := hN'.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, hNv, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul] at h1
    simp only [dotProduct_zero, zero_sub, smul_eq_mul] at h1
    set q := star v ⬝ᵥ N'.mulVec v with hq
    have hq0 : q = 0 := by
      have hr := (Complex.nonneg_iff.mp h2)
      have hr1 := (Complex.nonneg_iff.mp h1)
      have : (-((a : ℂ) * q)).re = -a * q.re := by simp
      rw [this] at hr1
      have : q.re = 0 := by nlinarith [hr.1, hr1.1]
      apply Complex.ext
      · simpa using this
      · simpa using hr.2.symm
    exact (hN'.dotProduct_mulVec_zero_iff v).mp hq0
  have hcol : ∀ (r : Fin n) (m : Fin (n-k)),
      N' r (e (Sum.inr m)) = ∑ l : Fin k, N' r (e (Sum.inl l)) * A l m := by
    intro r m
    have := congrFun (hker (Pi.single m 1)) r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [sum_rank h] at this
    simp [kvec, Matrix.mulVec, dotProduct, he] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib] at this
    rw [Finset.sum_neg_distrib] at this
    show N' r (e (Sum.inr m)) = _
    linear_combination this
  set P : Matrix (Fin k) (Fin k) ℂ := fun i j => N' (e (Sum.inl i)) (e (Sum.inl j)) with hP
  have hH : N'.IsHermitian := hN'.1
  have hconj : ∀ r s, N' s r = star (N' r s) := by
    intro r s
    have := congrFun (congrFun hH s) r
    simp only [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hPd : ∀ i j, P i j = N' (e (Sum.inl i)) (e (Sum.inl j)) := fun _ _ => rfl
  have hPH' : ∀ i j, P j i = star (P i j) := fun i j => by rw [hPd, hPd]; exact hconj _ _
  have hPH : P.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply]
    exact (hPH' j i).symm
  refine ⟨P, hPH, ?_⟩
  have hlr : ∀ i m, N' (e (Sum.inl i)) (e (Sum.inr m)) = (P * A) i m := by
    intro i m
    rw [hcol, Matrix.mul_apply]
  have hrl : ∀ m j, N' (e (Sum.inr m)) (e (Sum.inl j)) = (A.conjTranspose * P) m j := by
    intro m j
    rw [hconj, hlr, Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul, Matrix.conjTranspose_apply, hPH' j l]
  have hrr : ∀ m m', N' (e (Sum.inr m)) (e (Sum.inr m')) = (A.conjTranspose * P * A) m m' := by
    intro m m'
    rw [hcol, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrl]
  ext a b
  obtain ⟨s, rfl⟩ := e.surjective a
  obtain ⟨s', rfl⟩ := e.surjective b
  rw [blk_apply]
  rcases s with i | m <;> rcases s' with j | m'
  · simp [hPd]
  · simpa using hlr i m'
  · simpa using hrl m j
  · simpa using hrr m m'

end P12Aux

namespace P12Aux

lemma Phi_smul {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    Phi p (t • M) = t • Phi p M := by
  ext i j; simp [Phi_apply]

lemma suff_one {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2)
    (hkn : k < d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ)
    (hK : K.PosDef) (hblock : permuteMatrix p (flatMatrix rho) = rankBlockMatrix hkn.le K A)
    (hinjective : NoZeroMarginalPerturbation hkn.le p A)
    (sig : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (hsig : sig ∈ finiteCouplingSet rho1 rho2)
    (a : ℝ) (ha : 0 < a) (hle : (rho - (a : ℂ) • sig).PosSemidef) : sig = rho := by
  have hPhi : Phi p rho = rankBlockMatrix hkn.le K A := hblock
  have hN' : (Phi p sig).PosSemidef := (Phi_psd_iff p sig).mpr hsig.1.1
  have hle' : (rankBlockMatrix hkn.le K A - (a : ℂ) • Phi p sig).PosSemidef := by
    have := (Phi_psd_iff p _).mpr hle
    rwa [Phi_sub, Phi_smul, hPhi] at this
  obtain ⟨P, hPH, hPe⟩ := block_le hkn.le K A (Phi p sig) a ha hN' hle'
  have hL : (P - K).IsHermitian := hPH.sub hK.1
  have hQ : physicalPerturbation hkn.le p A (P - K) = sig - rho := by
    apply Phi_inj p
    rw [Phi_phys, Phi_sub, hPe, hPhi, blk_sub]
  have h1 : traceRight (physicalPerturbation hkn.le p A (P - K)) = 0 := by
    rw [hQ, traceRight_sub, hsig.2.1, hmem.2.1, sub_self]
  have h2 : traceLeft (physicalPerturbation hkn.le p A (P - K)) = 0 := by
    rw [hQ, traceLeft_sub, hsig.2.2, hmem.2.2, sub_self]
  have h0 := hinjective _ hL h1 h2
  have : P = K := sub_eq_zero.mp h0
  subst this
  apply Phi_inj p
  rw [hPe, hPhi]

end P12Aux

open P12Aux

theorem solution {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (hm1 : IsDensityMatrix rho1) (hm2 : IsDensityMatrix rho2)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2) (hrank : rho.rank = k)
    (hkn : k < d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ)
    (hK : K.PosDef) (hblock : permuteMatrix p (flatMatrix rho) = rankBlockMatrix hkn.le K A)
    (hinjective : NoZeroMarginalPerturbation hkn.le p A) :
    rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2) := by
  refine ⟨hmem, ?_⟩
  intro x1 hx1 x2 hx2 hseg
  obtain ⟨a, b, ha, hb, hab, hrho⟩ := hseg
  have hb' : b = 1 - a := by linarith
  refine suff_one rho1 rho2 rho hmem hkn p A K hK hblock hinjective x1 hx1 a ha ?_
  have : rho - (a : ℂ) • x1 = (b : ℂ) • x2 := by
    rw [← hrho]
    ext i j
    simp [Complex.real_smul]
  rw [this]
  exact hx2.1.1.smul (by exact_mod_cast hb.le)
