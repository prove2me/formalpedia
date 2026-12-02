-- Prove2me | solution 1 for SparseSDP.TwoSided.proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:45:59.942241+00:00
-- url     : https://prove2.me/submissions/ff252430-f8a5-4f77-9f64-72d571f07ab4

import Definitions.hex_a6.hex_ad.Def_SparseSDP_TwoSided_Dall
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace SparseSDP.TwoSided

lemma eigset_eq_spectrum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    {μ : ℝ | ∃ v : ι → 𝕜, v ≠ 0 ∧ A *ᵥ v = (μ : 𝕜) • v} = spectrum ℝ A := by
  ext μ
  rw [← spectrum.algebraMap_mem_iff 𝕜, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

lemma lamMax_eq_sSup_spectrum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : lamMax A = sSup (spectrum ℝ A) := by
  rw [lamMax, eigset_eq_spectrum]

lemma le_lamMax_one {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) :
    A ≤ (lamMax A) • (1 : Matrix ι ι 𝕜) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  apply le_algebraMap_of_spectrum_le (R := ℝ) (ha := hA)
  intro x hx
  rw [lamMax_eq_sSup_spectrum]
  have hbd : BddAbove (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddAbove
  exact le_csSup hbd hx

lemma trace_mul_psd {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hC]
  change 0 ≤ RCLike.re (A * (Cᴴ * C)).trace
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (RCLike.nonneg_iff.mp ((hA.mul_mul_conjTranspose_same C).trace_nonneg)).1

lemma hs_spectral_bound {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hX : X.PosSemidef) :
    hs A X ≤ lamMax A * RCLike.re X.trace := by
  have hpos := trace_mul_psd (Matrix.le_iff.mp (le_lamMax_one A hA)) hX
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, map_sub, RCLike.smul_re] at hpos
  simpa only [hs, hA.eq] using (sub_nonneg.mp hpos)

lemma hs_add_l {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (A B X : Matrix ι ι 𝕜) : hs (A+B) X = hs A X + hs B X := by
  simp [hs, Matrix.add_mul]
lemma hs_sub_l {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (A B X : Matrix ι ι 𝕜) : hs (A-B) X = hs A X - hs B X := by
  simp [hs, Matrix.sub_mul]
lemma hs_smul_l {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (a : ℝ) (A X : Matrix ι ι 𝕜) : hs (a • A) X = a * hs A X := by
  simp [hs, Matrix.smul_mul, RCLike.smul_re]
lemma hs_sum_l {𝕜 : Type*} [RCLike 𝕜] {ι k : Type*} [Fintype ι] [Fintype k]
    (A : k → Matrix ι ι 𝕜) (X : Matrix ι ι 𝕜) :
    hs (∑ j, A j) X = ∑ j, hs (A j) X := by
  simp [hs, Matrix.conjTranspose_sum, Matrix.sum_mul]
lemma hs_one {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι 𝕜) : hs 1 X = RCLike.re X.trace := by
  simp [hs]
lemma hs_block {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (C : Matrix ι ι 𝕜) (Y : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝕜) :
    hs (Matrix.fromBlocks C 0 0 0) Y = hs C Y.toBlocks₁₁ := by
  simp [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.conjTranspose_apply, Matrix.toBlocks₁₁]

lemma hs_D0 {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (C : Matrix (Fin n) (Fin n) 𝕜)
    (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (R g : ℝ)
    (hR : R ≠ 0) (hY : RCLike.re Y.trace = R) :
    hs (D0 C R g) Y = hs C Y.toBlocks₁₁ - g := by
  rw [D0, hs_sub_l, hs_block, hs_smul_l, hs_one, hY, div_mul_cancel₀ _ hR]
lemma hs_Dj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (R b : ℝ)
    (hR : R ≠ 0) (hY : RCLike.re Y.trace = R) :
    hs (Dj A b R) Y = b - hs A Y.toBlocks₁₁ := by
  rw [Dj, hs_sub_l, hs_block, hs_smul_l, hs_one, hY, div_mul_cancel₀ _ hR]

lemma trace_block_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜} (hY : Y.PosSemidef) :
    RCLike.re Y.toBlocks₁₁.trace ≤ RCLike.re Y.trace := by
  have h := (RCLike.nonneg_iff.mp (hY.diag_nonneg (i := Sum.inr ()))).1
  simpa [Matrix.trace, Matrix.diag, Matrix.toBlocks₁₁, Fintype.sum_sum_type,
    map_sum, map_add] using h

lemma minOver_le_weighted {k : ℕ} [NeZero k] (f p : Fin k → ℝ)
    (hp : p ∈ Simplex k 1) : minOver f ≤ ∑ j, p j * f j := by
  calc
    _ = ∑ j, p j * minOver f := by rw [← Finset.sum_mul, hp.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.inf'_le _ (Finset.mem_univ j)) (hp.1 j)

lemma adj_isHermitian {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {k : ℕ}
    (A : Fin k → Matrix ι ι 𝕜) (hA : ∀ j, (A j).IsHermitian) (p : Fin k → ℝ) :
    (adj A p).IsHermitian := by
  unfold adj
  exact isSelfAdjoint_sum _ (fun j _ => (hA j).smul (IsSelfAdjoint.all _))

lemma hs_adj {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {k : ℕ}
    (A : Fin k → Matrix ι ι 𝕜) (p : Fin k → ℝ) (X : Matrix ι ι 𝕜) :
    hs (adj A p) X = ∑ j, p j * hs (A j) X := by
  rw [adj, hs_sum_l]
  simp_rw [hs_smul_l]

lemma payoff_upper {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} [NeZero k] (A : Fin k → Matrix ι ι 𝕜) (hA : ∀ j, (A j).IsHermitian)
    (R : ℝ) (X : Matrix ι ι 𝕜) (p : Fin k → ℝ) (hX : X ∈ Spect R)
    (hp : p ∈ Simplex k 1) :
    minOver (fun j => hs (A j) X) ≤ R * lamMax (adj A p) := by
  calc
    _ ≤ ∑ j, p j * hs (A j) X := minOver_le_weighted _ _ hp
    _ = hs (adj A p) X := (hs_adj A p X).symm
    _ ≤ _ := by simpa only [hX.2, mul_comm] using hs_spectral_bound (adj_isHermitian A hA p) hX.1

lemma saddle_sandwich {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} [NeZero k] (A : Fin k → Matrix ι ι 𝕜) (hA : ∀ j, (A j).IsHermitian)
    (R : ℝ) (X : Matrix ι ι 𝕜) (p : Fin k → ℝ) (hX : X ∈ Spect R)
    (hp : p ∈ Simplex k 1) :
    minOver (fun j => hs (A j) X) ≤ saddleValue A R 1 ∧
      saddleValue A R 1 ≤ R * lamMax (adj A p) := by
  have hbd : BddAbove {v | ∃ Y ∈ (Spect R : Set (Matrix ι ι 𝕜)),
      v = (1 : ℝ) * minOver (fun j => hs (A j) Y)} := by
    refine ⟨R * lamMax (adj A p), ?_⟩
    rintro v ⟨Y, hY, rfl⟩
    simpa only [one_mul] using payoff_upper A hA R Y p hY hp
  constructor
  · apply le_csSup hbd
    exact ⟨X, hX, by simp⟩
  · change sSup _ ≤ _
    refine csSup_le ?_ ?_
    · exact ⟨_, X, hX, rfl⟩
    · rintro v ⟨Y, hY, rfl⟩
      simpa only [one_mul] using payoff_upper A hA R Y p hY hp

lemma dall_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (I : Instance 𝕜 n m)
    (hC : I.C.IsHermitian) (hA : ∀ j, (I.A j).IsHermitian) (R g : ℝ) :
    ∀ j, (Dall I R g j).IsHermitian := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (hC.fromBlocks (by simp) isHermitian_zero).sub (isHermitian_one.smul (IsSelfAdjoint.all _))
  · exact (isHermitian_one.smul (IsSelfAdjoint.all _)).sub ((hA j).fromBlocks (by simp) isHermitian_zero)

lemma block_posSemidef {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι 𝕜} {D : Matrix κ κ 𝕜} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks (by simp) hD.isHermitian) fun z => ?_
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum] using
    add_nonneg (hA.dotProduct_mulVec_nonneg (fun i => z (Sum.inl i)))
      (hD.dotProduct_mulVec_nonneg (fun i => z (Sum.inr i)))

noncomputable def primalLift {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜 :=
  Matrix.fromBlocks X 0 0 ((R - RCLike.re X.trace) • (1 : Matrix Unit Unit 𝕜))

lemma primalLift_spect {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) (hX : X.PosSemidef) (htr : RCLike.re X.trace ≤ R) :
    primalLift X R ∈ (Spect R : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜)) := by
  constructor
  · exact block_posSemidef hX (Matrix.PosSemidef.one.smul (sub_nonneg.mpr htr))
  · simp [primalLift, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, map_sum,
      RCLike.smul_re]

lemma low_obj {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (I : Instance 𝕜 n m)
    (R g : ℝ) (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜)
    (hR : R ≠ 0) (hY : RCLike.re Y.trace = R) :
    lowCert I R g Y ≤ hs I.C Y.toBlocks₁₁ - g := by
  have h : lowCert I R g Y ≤ hs (Dall I R g 0) Y :=
    Finset.inf'_le _ (Finset.mem_univ _)
  simpa only [Dall, Fin.cases_zero, hs_D0 _ _ _ _ hR hY] using h

lemma low_con {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (I : Instance 𝕜 n m)
    (R g : ℝ) (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜)
    (hR : R ≠ 0) (hY : RCLike.re Y.trace = R) (j : Fin m) :
    lowCert I R g Y ≤ I.b j - hs (I.A j) Y.toBlocks₁₁ := by
  have h : lowCert I R g Y ≤ hs (Dall I R g j.succ) Y :=
    Finset.inf'_le _ (Finset.mem_univ _)
  simpa only [Dall, Fin.cases_succ, hs_Dj _ _ _ _ hR hY] using h

end SparseSDP.TwoSided

open SparseSDP.TwoSided in
theorem solution {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (I : Instance 𝕜 n m)
    (R r g ξ OPT : ℝ) (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (p : Fin (m + 1) → ℝ)
    (hC : I.C.IsHermitian) (hA : ∀ j, (I.A j).IsHermitian) (hR : 1 ≤ R) (hr : 1 ≤ r)
    (hb : ∀ j, |I.b j| ≤ R) (hg : |g| ≤ R) (hSD : StrongDuality I R r OPT)
    (hY : Y ∈ (Spect R : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜)))
    (hp : p ∈ Simplex (m + 1) 1) (hgap : gap (Dall I R g) R 1 Y p ≤ ξ) :
    (lowCert I R g Y ≤ gameValue I R g ∧ gameValue I R g ≤ upCert I R g p ∧
      upCert I R g p - lowCert I R g Y ≤ ξ) ∧
    (Attainable I R g → 0 ≤ gameValue I R g ∧ 0 ≤ upCert I R g p) ∧
    (∀ ζ : ℝ, 0 ≤ ζ → -ζ ≤ upCert I R g p →
      Y.toBlocks₁₁.PosSemidef ∧ RCLike.re (Matrix.trace Y.toBlocks₁₁) ≤ R ∧
      g - ξ - ζ ≤ hs I.C Y.toBlocks₁₁ ∧
      ∀ j, hs (I.A j) Y.toBlocks₁₁ ≤ I.b j + ξ + ζ) ∧
    (∀ τ : ℝ, 0 ≤ τ → OPT + (1 + r) * τ ≤ g → gameValue I R g ≤ -τ)  := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRn : R ≠ 0 := ne_of_gt hRpos
  have hD := dall_isHermitian I hC hA R g
  obtain ⟨hl, hu⟩ := saddle_sandwich (Dall I R g) hD R Y p hY hp
  change lowCert I R g Y ≤ gameValue I R g at hl
  change gameValue I R g ≤ upCert I R g p at hu
  have hgap' : upCert I R g p - lowCert I R g Y ≤ ξ := by
    simpa only [gap, upCert, lowCert, one_mul] using hgap
  refine ⟨⟨hl, hu, hgap'⟩, ?_, ?_, ?_⟩
  · rintro ⟨X, hX, htr, hobj, hcon⟩
    let Z := primalLift X R
    have hZ : Z ∈ (Spect R : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜)) :=
      primalLift_spect X R hX htr
    have hlow : 0 ≤ lowCert I R g Z := by
      apply Finset.le_inf' Finset.univ_nonempty
      intro j hj
      refine Fin.cases ?_ (fun j => ?_) j
      · change 0 ≤ hs (D0 I.C R g) Z
        rw [hs_D0 _ _ _ _ hRn hZ.2]
        simpa [Z, primalLift] using sub_nonneg.mpr hobj
      · change 0 ≤ hs (Dj (I.A j) (I.b j) R) Z
        rw [hs_Dj _ _ _ _ hRn hZ.2]
        simpa [Z, primalLift] using sub_nonneg.mpr (hcon j)
    have hz := (saddle_sandwich (Dall I R g) hD R Z p hZ hp).1
    change lowCert I R g Z ≤ gameValue I R g at hz
    exact ⟨hlow.trans hz, (hlow.trans hz).trans hu⟩
  · intro ζ hζ huc
    have hlo : -ξ - ζ ≤ lowCert I R g Y := by linarith
    refine ⟨hY.1.submatrix Sum.inl, (trace_block_le hY.1).trans_eq hY.2, ?_, ?_⟩
    · have := low_obj I R g Y hRn hY.2
      linarith
    · intro j
      have := low_con I R g Y hRn hY.2 j
      linarith
  · intro τ hτ hthr
    obtain ⟨y, hy, hopt, hsum⟩ := hSD.2.2.2
    have hsum0 : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy.1 j
    unfold gameValue saddleValue
    refine csSup_le ?_ ?_
    · exact ⟨_, Y, hY, rfl⟩
    · rintro v ⟨Z, hZ, rfl⟩
      simp only [one_mul]
      have hpsd := hZ.1.submatrix Sum.inl
      have hdual : hs I.C Z.toBlocks₁₁ ≤ hs (adj I.A y) Z.toBlocks₁₁ := by
        have hpsd' : Z.toBlocks₁₁.PosSemidef := hpsd
        have ht := trace_mul_psd hy.2 hpsd'
        have hh : 0 ≤ hs (adj I.A y - I.C) Z.toBlocks₁₁ := by
          simpa only [hs, hy.2.isHermitian.eq] using ht
        rw [hs_sub_l] at hh
        linarith
      have hobj := low_obj I R g Z hRn hZ.2
      have hcon : (∑ j, y j) * lowCert I R g Z ≤
          OPT - hs (adj I.A y) Z.toBlocks₁₁ := by
        have hc := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left (low_con I R g Z hRn hZ.2 j) (hy.1 j))
        rw [← Finset.sum_mul] at hc
        rw [hs_adj]
        calc
          _ ≤ ∑ j, y j * (I.b j - hs (I.A j) Z.toBlocks₁₁) := hc
          _ = _ := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib]
            have he : ∑ j, y j * I.b j = OPT := by simpa [mul_comm] using hopt
            rw [he]
      have htotal : (1 + ∑ j, y j) * lowCert I R g Z ≤ OPT - g := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hsum hτ
      have hden : 0 < 1 + ∑ j, y j := by linarith
      change lowCert I R g Z ≤ -τ
      by_contra h
      have hpos := mul_pos hden (sub_pos.mpr (lt_of_not_ge h))
      nlinarith

