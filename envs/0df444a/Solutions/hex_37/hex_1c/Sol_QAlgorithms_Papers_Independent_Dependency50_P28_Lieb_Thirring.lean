-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P28.Lieb_Thirring
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:11:43.102818+00:00
-- url     : https://prove2.me/submissions/b6edcd69-c98e-44f7-bb8b-dea255493e47

import Definitions.hex_5a.hex_25.Def_QAlgorithms_Papers_Independent_Dependency50_P28

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Topology
open Matrix Filter
open QAlgorithms.Papers.Independent.Dependency50.P28 (tr)
open QAlgorithms.Papers.Independent.Information100.P60 (Mat copies)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)

namespace LiebThirringProof

variable {I K : Type} [Fintype I] [DecidableEq I]

/-! ### Spectral powers and trace monotonicity -/

private def diag (a : I → ℝ) : Mat I := diagonal fun i => (a i : ℂ)

private def conjU (U : unitaryGroup I ℂ) (X : Mat I) : Mat I :=
  Unitary.conjStarAlgAut ℝ (Mat I) U X

private lemma conjU_eq (U : unitaryGroup I ℂ) (X : Mat I) :
    conjU U X = (U : Mat I) * X * (U : Mat I)ᴴ := rfl

private lemma conjU_mul (U : unitaryGroup I ℂ) (X Y : Mat I) :
    conjU U (X * Y) = conjU U X * conjU U Y := map_mul (Unitary.conjStarAlgAut ℝ _ U) _ _

private lemma conjU_psd (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (conjU U X).PosSemidef := by
  rw [conjU_eq]
  exact hX.mul_mul_conjTranspose_same _

private lemma tr_conjU (U : unitaryGroup I ℂ) (X : Mat I) : tr (conjU U X) = tr X := by
  rw [tr, tr, conjU_eq, Matrix.trace_mul_comm, ← mul_assoc]
  change ((star (U : Mat I) * (U : Mat I)) * X).trace.re = _
  rw [Unitary.coe_star_mul_self, one_mul]

omit [DecidableEq I] in
private lemma tr_eq_sum (X : Mat I) : tr X = ∑ i, (X i i).re := by
  change (∑ i, X i i).re = _
  exact map_sum Complex.reCLM _ _

private lemma tr_diag (a : I → ℝ) : tr (diag a) = ∑ i, a i := by
  simp [tr_eq_sum, diag]

omit [Fintype I] in
private lemma psd_diag (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : (diag a).PosSemidef := by
  rw [diag, Matrix.posSemidef_diagonal_iff]
  intro i
  exact RCLike.ofReal_nonneg.mpr (ha i)

private lemma spectral {X : Mat I} (hX : X.PosSemidef) :
    X = conjU hX.1.eigenvectorUnitary (diag hX.1.eigenvalues) := by
  exact hX.1.spectral_theorem

private lemma cfc_conjU (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef)
    (f : ℝ → ℝ) : cfc f (conjU U X) = conjU U (cfc f X) := by
  let F := (Unitary.conjStarAlgAut ℝ (Mat I) U).toStarAlgHom
  exact (F.map_cfc f X ((Set.toFinite _).continuousOn _) (by
    change Continuous F.toAlgHom.toLinearMap
    exact LinearMap.continuous_of_finiteDimensional _) hX.1.isSelfAdjoint
    (conjU_psd U hX).1.isSelfAdjoint).symm

private def diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I where
  toFun := diag
  map_one' := by simp [diag, ← Matrix.diagonal_one]
  map_mul' a b := by simp [diag, Matrix.diagonal_mul_diagonal, Pi.mul_apply]
  map_zero' := by simp [diag]
  map_add' a b := by simp [diag, ← Matrix.diagonal_add, Pi.add_apply]
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [diag, Matrix.diagonal, Matrix.algebraMap_matrix_apply, h]
  map_star' a := by simp [diag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_apply]

private lemma cfc_diag (a : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diag a) = diag (fun i => f (a i)) := by
  let A := diag a
  have hA : IsSelfAdjoint A := by
    simp [A, IsSelfAdjoint, diag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have ha (i : I) : a i ∈ spectrum ℝ A := by
    apply spectrum.of_algebraMap_mem ℂ
    change (a i : ℂ) ∈ spectrum ℂ (diagonal fun j => (a j : ℂ))
    rw [spectrum_diagonal]
    exact ⟨i, rfl⟩
  let ev : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (I → ℝ) :=
    { toFun := fun f i => f ⟨a i, ha i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let F : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Mat I := diagHom.comp ev
  have hF : Continuous F := by
    change Continuous (fun f : C(spectrum ℝ A, ℝ) => diag (fun i => f ⟨a i, ha i⟩))
    have hdiag : Continuous (diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I) := by
      change Continuous (diagHom (I := I)).toAlgHom.toLinearMap
      exact LinearMap.continuous_of_finiteDimensional _
    exact hdiag.comp (continuous_pi fun i => continuous_eval_const (⟨a i, ha i⟩ : spectrum ℝ A))
  rw [cfc_apply f A hA ((Set.toFinite _).continuousOn _),
    cfcHom_eq_of_continuous_of_map_id hA F hF rfl]
  rfl

private def mpow (X : Mat I) (r : ℝ) : Mat I := cfc (fun x : ℝ => x ^ r) X

private lemma supportPower_eq (X : Mat I) {r : ℝ} (hr : 0 < r) :
    supportPower X r = mpow X r := by
  unfold supportPower mpow
  congr 1
  funext x
  by_cases hx : x = 0 <;> simp [hx, Real.zero_rpow hr.ne']

private lemma mpow_diag (a : I → ℝ) (r : ℝ) :
    mpow (diag a) r = diag (fun i => a i ^ r) := cfc_diag _ _

private lemma mpow_conjU (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) (r : ℝ) :
    mpow (conjU U X) r = conjU U (mpow X r) := cfc_conjU U hX _

private lemma mpow_psd {X : Mat I} (hX : X.PosSemidef) (r : ℝ) :
    (mpow X r).PosSemidef := by
  rw [spectral hX, mpow_conjU _ (psd_diag _ hX.eigenvalues_nonneg), mpow_diag]
  exact conjU_psd _ (psd_diag _ fun i => Real.rpow_nonneg (hX.eigenvalues_nonneg i) _)

private lemma diag_mul_diag (a b : I → ℝ) : diag a * diag b = diag (fun i => a i * b i) := by
  simp [diag, Matrix.diagonal_mul_diagonal]

omit [DecidableEq I] in
private lemma tr_nonneg {X : Mat I} (hX : X.PosSemidef) : 0 ≤ tr X := by
  rw [tr_eq_sum]
  exact Finset.sum_nonneg fun i _ => Complex.re_le_re (hX.diag_nonneg (i := i))

private lemma re_diag_conj (U : unitaryGroup I ℂ) (a : I → ℝ) (i : I) :
    (conjU U (diag a) i i).re = ∑ j, ‖(U : Mat I) i j‖ ^ 2 * a j := by
  rw [conjU_eq]
  rw [Matrix.mul_apply]
  simp only [diag, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    show (fun z : ℂ => z.re) = Complex.reCLM from rfl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((U : Mat I) i j * (a j : ℂ)) * star ((U : Mat I) i j)).re = _
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma row_weights_sum (U : unitaryGroup I ℂ) (i : I) :
    (∑ j, ‖(U : Mat I) i j‖ ^ 2) = 1 := by
  have h := re_diag_conj U (fun _ => 1) i
  have hdiag : diag (fun _ : I => 1) = 1 := by simp [diag, ← Matrix.diagonal_one]
  simpa [hdiag, conjU, Matrix.one_apply] using h.symm

private lemma diag_rpow_le {X : Mat I} (hX : X.PosSemidef) {r : ℝ} (hr : 1 ≤ r) (i : I) :
    (X i i).re ^ r ≤ (mpow X r i i).re := by
  let U := hX.1.eigenvectorUnitary
  rw [spectral hX, mpow_conjU _ (psd_diag _ hX.eigenvalues_nonneg), mpow_diag,
    re_diag_conj, re_diag_conj]
  exact (convexOn_rpow hr).map_sum_le (fun j _ => sq_nonneg _) (row_weights_sum U i)
    (fun j _ => hX.eigenvalues_nonneg j)

omit [DecidableEq I] in
private lemma psd_sandwich {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B * A).PosSemidef := by
  simpa only [hA.1.eq] using hB.mul_mul_conjTranspose_same A

private lemma coe_star_unitary (U : unitaryGroup I ℂ) :
    ((star U : unitaryGroup I ℂ) : Mat I) = (U : Mat I)ᴴ := Unitary.coe_star

private lemma conjU_star_conjU (U : unitaryGroup I ℂ) (X : Mat I) :
    conjU (star U) (conjU U X) = X := by
  rw [conjU_eq, conjU_eq, coe_star_unitary, Matrix.conjTranspose_conjTranspose]
  have h : (U : Mat I)ᴴ * (U : Mat I) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [← mul_assoc ((U : Mat I)ᴴ), ← mul_assoc ((U : Mat I)ᴴ), h, one_mul,
    mul_assoc X, h, mul_one]

private lemma conjU_smul (U : unitaryGroup I ℂ) (M : Mat I) (s : ℝ) :
    conjU U (s • M) = s • conjU U M :=
  (Unitary.conjStarAlgAut ℝ (Mat I) U).toAlgEquiv.toLinearEquiv.map_smul s M

private lemma conjU_sub (U : unitaryGroup I ℂ) (X Y : Mat I) :
    conjU U (X - Y) = conjU U X - conjU U Y := map_sub (Unitary.conjStarAlgAut ℝ _ U) _ _

private lemma tr_mpow_mono {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hXY : X ≤ Y) {r : ℝ} (hr : 1 ≤ r) : tr (mpow X r) ≤ tr (mpow Y r) := by
  let U := hX.1.eigenvectorUnitary
  let a := hX.1.eigenvalues
  let Y' := conjU (star U) Y
  have hy' : Y'.PosSemidef := conjU_psd _ hY
  have hX' : conjU (star U) X = diag a := by
    conv_lhs => rw [spectral hX, conjU_star_conjU]
  have hdiff : (Y' - diag a).PosSemidef := by
    have h := conjU_psd (star U) (Matrix.le_iff.mp hXY)
    rwa [conjU_sub, hX'] at h
  calc
    tr (mpow X r) = ∑ i, a i ^ r := by
      rw [spectral hX, mpow_conjU _ (psd_diag _ hX.eigenvalues_nonneg), mpow_diag, tr_conjU, tr_diag]
    _ ≤ tr (mpow Y' r) := by
      rw [tr_eq_sum]
      refine Finset.sum_le_sum fun i _ => (Real.rpow_le_rpow (hX.eigenvalues_nonneg i) ?_
        (zero_le_one.trans hr)).trans (diag_rpow_le hy' hr i)
      have h := Complex.re_le_re (hdiff.diag_nonneg (i := i))
      simpa [diag, sub_nonneg] using h
    _ = tr (mpow Y r) := by rw [mpow_conjU _ hY, tr_conjU]

omit [Fintype I] in
private lemma diag_smul (a : I → ℝ) (c : ℝ) : c • diag a = diag (fun i => c * a i) := by
  ext i j
  by_cases h : i = j <;> simp [diag, Matrix.diagonal, h, Complex.real_smul]

private lemma mpow_smul {X : Mat I} (hX : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    mpow (c • X) r = c ^ r • mpow X r := by
  rw [spectral hX, ← conjU_smul, diag_smul, mpow_conjU _ (psd_diag _ (fun i => mul_nonneg hc
    (hX.eigenvalues_nonneg i))), mpow_conjU _ (psd_diag _ hX.eigenvalues_nonneg), mpow_diag,
    mpow_diag, ← conjU_smul, diag_smul]
  congr 1
  ext i j
  simp [diag, Real.mul_rpow hc (hX.eigenvalues_nonneg _)]

omit [DecidableEq I] in
private lemma tr_smul (c : ℝ) (X : Mat I) : tr (c • X) = c * tr X := by
  simp [tr, Matrix.trace_smul, Complex.real_smul, Complex.mul_re]

/-! ### Pinching with respect to a finite partition -/

omit [DecidableEq I] in
/-- A finite sum of Gram matrices dominates the Gram matrix of the sum after scaling. -/
private lemma gram_sum_le [Fintype K] (M : K → Mat I) :
    (∑ k, M k)ᴴ * (∑ k, M k) ≤ (Fintype.card K : ℝ) • ∑ k, (M k)ᴴ * M k := by
  let G (i j : K) := (M i - M j)ᴴ * (M i - M j)
  have hG : (∑ i, ∑ j, G i j).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ =>
      Matrix.posSemidef_conjTranspose_mul_self _
  have h₁ : (∑ i : K, ∑ _j : K, (M i)ᴴ * M i) =
      (Fintype.card K : ℝ) • ∑ i, (M i)ᴴ * M i := by
    simp only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, Finset.sum_nsmul]
  have h₂ : (∑ _i : K, ∑ j : K, (M j)ᴴ * M j) =
      (Fintype.card K : ℝ) • ∑ i, (M i)ᴴ * M i := by
    rw [Finset.sum_comm, h₁]
  have h₃ : (∑ i, ∑ j, (M i)ᴴ * M j) = (∑ i, M i)ᴴ * (∑ j, M j) := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have h₄ : (∑ i, ∑ j, (M j)ᴴ * M i) = (∑ i, M i)ᴴ * (∑ j, M j) := by
    rw [Finset.sum_comm, h₃]
  have hEq : (∑ i, ∑ j, G i j) = (2 : ℝ) •
      ((Fintype.card K : ℝ) • (∑ i, (M i)ᴴ * M i) - (∑ i, M i)ᴴ * (∑ j, M j)) := by
    simp only [G, Matrix.conjTranspose_sub, sub_mul, mul_sub, Finset.sum_sub_distrib,
      h₁, h₂, h₃, h₄, two_smul]
    abel
  rw [hEq] at hG
  have h := hG.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h

private def pinched [DecidableEq K] (g : I → K) (B : Mat I) : Mat I :=
  Matrix.of fun i j => if g i = g j then B i j else 0

private lemma pinched_psd_and_bound [Fintype K] [DecidableEq K] (g : I → K) {B : Mat I} (hB : B.PosSemidef) :
    (pinched g B).PosSemidef ∧ B ≤ (Fintype.card K : ℝ) • pinched g B := by
  classical
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change B = Mᴴ * M at hM
  let E (k : K) : Mat I := diagonal fun i => if g i = k then 1 else 0
  have hE : (∑ k, E k) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [E, Matrix.sum_apply]
    · simp [E, Matrix.sum_apply, hij]
  have hsum : (∑ k, M * E k) = M := by rw [← Finset.mul_sum, hE, mul_one]
  have hp : (∑ k, (M * E k)ᴴ * (M * E k)) = pinched g B := by
    have hstar (k : K) : (E k)ᴴ = E k := by
      simp [E, Matrix.diagonal_conjTranspose, apply_ite]
    have hterm (k : K) : (M * E k)ᴴ * (M * E k) = E k * (B * E k) := by
      rw [Matrix.conjTranspose_mul, hstar, mul_assoc, ← mul_assoc Mᴴ, ← hM]
    simp only [hterm]
    ext i j
    by_cases hij : g i = g j
    · simp [pinched, Matrix.sum_apply, E, Matrix.diagonal_mul, Matrix.mul_diagonal, hij,
        ite_mul, mul_ite]
    · have hz (k : K) : (E k * (B * E k)) i j = 0 := by
        simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal]
        split_ifs with hi hj <;> simp_all
      simp [pinched, Matrix.sum_apply, hz, hij]
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self _
  · simpa only [hsum, hp, ← hM] using gram_sum_le (fun k => M * E k)

private lemma block_diagonalization [Fintype K] [DecidableEq K] (g : I → K) (a : K → ℝ) {B : Mat I}
    (hB : B.PosSemidef) : ∃ (U : unitaryGroup I ℂ) (b : I → ℝ), (∀ i, 0 ≤ b i) ∧
      pinched g B = conjU U (diag b) ∧ diag (a ∘ g) = conjU U (diag (a ∘ g)) ∧
      ∀ i j, g i ≠ g j → (U : Mat I) i j = 0 := by
  classical
  let F (k : K) := {i : I // g i = k}
  let e : (Σ k, F k) ≃ I := Equiv.sigmaFiberEquiv g
  let Bk (k : K) : Mat (F k) := B.submatrix Subtype.val Subtype.val
  have hBk (k : K) : (Bk k).PosSemidef := hB.submatrix _
  let V (k : K) := (hBk k).1.eigenvectorUnitary
  let b₀ (x : Σ k, F k) := (hBk x.1).1.eigenvalues x.2
  let R := reindexAlgEquiv ℂ ℂ e
  have hR (X : Mat (Σ k, F k)) (i j : I) : R X i j = X (e.symm i) (e.symm j) := rfl
  have hRstar (X : Mat (Σ k, F k)) : R Xᴴ = (R X)ᴴ := by
    ext i j
    simp only [hR, Matrix.conjTranspose_apply]
  have hRdiag (t : (Σ k, F k) → ℝ) : R (diag t) = diag (t ∘ e.symm) := by
    ext i j
    simp only [hR, diag, Matrix.diagonal, Function.comp_apply, Matrix.of_apply,
      Equiv.apply_eq_iff_eq]
  have hV : (blockDiagonal' (fun k => (V k : Mat (F k)))) *
      (blockDiagonal' (fun k => (V k : Mat (F k))))ᴴ = 1 := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have h : (fun k => (V k : Mat (F k)) * (V k : Mat (F k))ᴴ) = 1 := by
      funext k
      exact Matrix.mem_unitaryGroup_iff.mp (V k).2
    rw [h, Matrix.blockDiagonal'_one]
  let U : unitaryGroup I ℂ := ⟨R (blockDiagonal' fun k => (V k : Mat (F k))),
    Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, ← hRstar, ← map_mul, hV, map_one])⟩
  have hcast (k l : K) (h : k = l) (x : F k) :
      ((cast (congrArg F h) x : F l) : I) = (x : I) := by
    subst l
    rfl
  have hpinch : R (blockDiagonal' Bk) = pinched g B := by
    ext i j
    rw [hR, Matrix.blockDiagonal'_apply]
    change (if h : g i = g j then B i (((cast (congrArg F h.symm) (⟨j, rfl⟩ : F (g j))) : F (g i)) : I)
      else 0) = (if g i = g j then B i j else 0)
    split
    · rename_i h
      rw [hcast _ _ h.symm]
    · rfl
  have hconj (d : (k : K) → F k → ℝ) :
      R (blockDiagonal' fun k => conjU (V k) (diag (d k))) =
      conjU U (diag (fun i => d (e.symm i).1 (e.symm i).2)) := by
    have hdiag : blockDiagonal' (fun k => diag (d k)) =
        diag (fun x : Σ k, F k => d x.1 x.2) := Matrix.blockDiagonal'_diagonal _
    simp only [conjU_eq, Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_conjTranspose,
      map_mul, hRstar, hdiag, hRdiag, Function.comp_def, U]
  refine ⟨U, b₀ ∘ e.symm, fun i => (hBk (e.symm i).1).eigenvalues_nonneg _, ?_, ?_, ?_⟩
  · rw [← hpinch]
    change R (blockDiagonal' Bk) = conjU U (diag (fun i => (hBk (e.symm i).1).1.eigenvalues (e.symm i).2))
    rw [← hconj (fun k => (hBk k).1.eigenvalues)]
    have h : Bk = fun k => conjU (V k) (diag fun j => (hBk k).1.eigenvalues j) := by
      funext k
      exact spectral (hBk k)
    exact congrArg (fun M => R (blockDiagonal' M)) h
  · have hconst (k : K) : diag (fun _ : F k => a k) = (a k) • (1 : Mat (F k)) := by
      simpa [diag, ← Matrix.diagonal_one] using (diag_smul (fun _ : F k => 1) (a k)).symm
    have heq (k : K) : conjU (V k) (diag fun _ : F k => a k) = diag fun _ => a k := by
      rw [hconst, conjU_smul]
      simp [conjU]
    have h := hconj (fun k _ => a k)
    simp only [heq] at h
    have hdiag : blockDiagonal' (fun k => diag (fun _ : F k => a k)) =
        diag (fun x : Σ k, F k => a x.1) := Matrix.blockDiagonal'_diagonal _
    rw [hdiag] at h
    rw [hRdiag] at h
    exact h
  · intro i j hij
    change R (blockDiagonal' fun k => (V k : Mat (F k))) i j = 0
    rw [hR, Matrix.blockDiagonal'_apply]
    exact dif_neg hij

private lemma diag_conj_pinched [Fintype K] [DecidableEq K] (g : I → K) (B : Mat I) (U : unitaryGroup I ℂ)
    (hU : ∀ i j, g i ≠ g j → (U : Mat I) i j = 0) (i : I) :
    conjU (star U) B i i = conjU (star U) (pinched g B) i i := by
  simp only [conjU_eq, coe_star_unitary, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hij : g j = g i
  · by_cases hik : g k = g i
    · simp [pinched, hij, hik]
    · simp [hU k i hik]
  · simp [hU j i hij]

private lemma tr_diag_sandwich (a : I → ℝ) (B : Mat I) :
    tr (diag a * B * diag a) = ∑ i, (a i * a i) * (B i i).re := by
  rw [tr_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.mul_re]
  ring

private lemma pinched_trace_bound [Fintype K] [DecidableEq K] (g : I → K) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    {B : Mat I} (hB : B.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    tr (mpow (diag (a ∘ g) * pinched g B * diag (a ∘ g)) r) ≤
      tr (mpow (diag (a ∘ g)) r * mpow B r * mpow (diag (a ∘ g)) r) := by
  obtain ⟨U, b, hb, hP, hA, hU⟩ := block_diagonalization g a hB
  let d := a ∘ g
  have hp (i : I) : (conjU (star U) B i i).re = b i := by
    rw [diag_conj_pinched g B U hU i, hP, conjU_star_conjU]
    simp [diag]
  have hleft : diag d * pinched g B * diag d =
      conjU U (diag fun i => d i * b i * d i) := by
    change diag d = conjU U (diag d) at hA
    calc
      _ = conjU U (diag d) * conjU U (diag b) * conjU U (diag d) := by
        rw [← hA, ← hP]
      _ = _ := by simp only [← conjU_mul, diag_mul_diag]
  have hright : tr (mpow (diag d) r * mpow B r * mpow (diag d) r) =
      tr (mpow (diag d) r * mpow (conjU (star U) B) r * mpow (diag d) r) := by
    change diag d = conjU U (diag d) at hA
    have hA' : conjU (star U) (diag d) = diag d := by
      conv_lhs => rw [hA, conjU_star_conjU]
    have hd : (diag d).PosSemidef := psd_diag _ fun i => ha (g i)
    conv_lhs => rw [← tr_conjU (star U) _, conjU_mul, conjU_mul,
      ← mpow_conjU _ hd, ← mpow_conjU _ hB, hA']
  change tr (mpow (diag d * pinched g B * diag d) r) ≤ _
  have hnn : ∀ i, 0 ≤ d i := fun i => ha (g i)
  rw [hright, hleft, mpow_conjU _ (psd_diag _ fun i => mul_nonneg
    (mul_nonneg (hnn i) (hb i)) (hnn i)), tr_conjU, mpow_diag, tr_diag, mpow_diag,
    tr_diag_sandwich]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.mul_rpow (mul_nonneg (hnn i) (hb i)) (hnn i),
    Real.mul_rpow (hnn i) (hb i), mul_right_comm, ← hp i]
  exact mul_le_mul_of_nonneg_left (diag_rpow_le (conjU_psd _ hB) hr i) (mul_nonneg (Real.rpow_nonneg (hnn i) _) (Real.rpow_nonneg (hnn i) _))

private lemma pinching_estimate [Fintype K] [DecidableEq K] (g : I → K) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    {B : Mat I} (hB : B.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    tr (mpow (diag (a ∘ g) * B * diag (a ∘ g)) r) ≤ (Fintype.card K : ℝ) ^ r *
      tr (mpow (diag (a ∘ g)) r * mpow B r * mpow (diag (a ∘ g)) r) := by
  let A := diag (a ∘ g)
  have hA : A.PosSemidef := psd_diag _ fun i => ha (g i)
  obtain ⟨hp, hle⟩ := pinched_psd_and_bound g hB
  let m : ℝ := Fintype.card K
  have hm : 0 ≤ m := by positivity
  have hmono : A * B * A ≤ m • (A * pinched g B * A) := by
    have h := (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same A
    rwa [hA.1.eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← Matrix.le_iff] at h
  calc
    tr (mpow (A * B * A) r) ≤ tr (mpow (m • (A * pinched g B * A)) r) :=
      tr_mpow_mono (psd_sandwich hA hB) ((psd_sandwich hA hp).smul hm) hmono hr
    _ = m ^ r * tr (mpow (A * pinched g B * A) r) := by
      rw [mpow_smul (psd_sandwich hA hp) hm, tr_smul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pinched_trace_bound g a ha hB hr) (Real.rpow_nonneg hm _)

/-! ### Tensor powers and removal of the pinching factor -/

omit [DecidableEq I] in
private lemma copies_mul (n : ℕ) (A B : Mat I) : copies n (A * B) = copies n A * copies n B := by
  ext x y
  simp only [copies, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k j => A (x k) j * B j (y k))

omit [Fintype I] in
private lemma copies_diag (n : ℕ) (a : I → ℝ) :
    copies n (diag a) = diag (fun x => ∏ k, a (x k)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [copies, diag, Complex.ofReal_prod]
  · have hxy : ∃ k, x k ≠ y k := by
      by_contra! hnone
      exact h (funext hnone)
    obtain ⟨k, hk⟩ := hxy
    simp only [diag, Matrix.diagonal_apply_ne _ h, copies, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk)

omit [Fintype I] [DecidableEq I] in
private lemma copies_conjTranspose (n : ℕ) (A : Mat I) :
    copies n Aᴴ = (copies n A)ᴴ := by
  ext i j
  simp only [copies, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

omit [Fintype I] in
private lemma copies_one (n : ℕ) : copies n (1 : Mat I) = 1 := by
  have h (I : Type) [DecidableEq I] : diag (fun _ : I => 1) = (1 : Mat I) := by
    simp [diag, ← Matrix.diagonal_one]
  rw [← h I, copies_diag]
  simpa using h (Fin n → I)

private def copiesU (n : ℕ) (U : unitaryGroup I ℂ) : unitaryGroup (Fin n → I) ℂ :=
  ⟨copies n (U : Mat I), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, ← copies_conjTranspose, ← copies_mul,
      show (U : Mat I) * (U : Mat I)ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, copies_one])⟩

private lemma copies_conjU (n : ℕ) (U : unitaryGroup I ℂ) (A : Mat I) :
    copies n (conjU U A) = conjU (copiesU n U) (copies n A) := by
  simp only [conjU_eq, copies_mul, copies_conjTranspose, copiesU]

private lemma copies_psd (n : ℕ) {A : Mat I} (hA : A.PosSemidef) :
    (copies n A).PosSemidef := by
  rw [spectral hA, copies_conjU, copies_diag]
  exact conjU_psd _ (psd_diag _ fun i => Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (i k))

private lemma copies_mpow (n : ℕ) {A : Mat I} (hA : A.PosSemidef) (r : ℝ) :
    copies n (mpow A r) = mpow (copies n A) r := by
  rw [spectral hA, mpow_conjU _ (psd_diag _ hA.eigenvalues_nonneg), mpow_diag, copies_conjU,
    copies_conjU, copies_diag, copies_diag, mpow_conjU _ (psd_diag _ fun i =>
      Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (i k)), mpow_diag]
  congr 2
  funext i
  exact Real.finsetProd_rpow _ _ (fun k _ => hA.eigenvalues_nonneg (i k)) r

private lemma tr_copies (n : ℕ) {A : Mat I} (hA : A.PosSemidef) : tr (copies n A) = tr A ^ n := by
  rw [spectral hA, copies_conjU, copies_diag, tr_conjU, tr_conjU, tr_diag, tr_diag]
  exact (Fintype.sum_pow _ n).symm

/-- Coordinates with the same multiplicities have the same tensor eigenvalue. -/
private def multiplicities (n : ℕ) (x : Fin n → I) : I → Fin (n + 1) :=
  fun i => ⟨(Finset.univ.filter fun k => x k = i).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => x k = i))⟩

private lemma tensor_diag_multiplicities (n : ℕ) (a : I → ℝ) :
    copies n (diag a) = diag ((fun c : I → Fin (n + 1) => ∏ i, a i ^ (c i).val) ∘ multiplicities n) := by
  rw [copies_diag]
  congr 1
  funext x
  simpa only [Function.comp_apply, multiplicities, Finset.prod_const] using
    (Finset.prod_fiberwise' Finset.univ x a).symm

private lemma tensor_pinching_limit {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (d : ℕ) (h : ∀ n : ℕ, x ^ n ≤ ((n : ℝ) + 1) ^ ((d : ℝ) * r) * y ^ n) : x ≤ y := by
  let c : ℝ := (d : ℝ) * r
  have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (n : ℝ)) * y)
      Filter.atTop (nhds y) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have ht' := (tendsto_rpow_div_mul_add c 1 (-1) (by norm_num)).comp ht
    have hrewrite : (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (1 * ((n : ℝ) + 1) + (-1)))) =
        (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (n : ℝ))) := by
      funext n
      simp
    change Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (1 * ((n : ℝ) + 1) + (-1)))) _ _ at ht'
    rw [hrewrite] at ht'
    simpa only [one_mul] using ht'.mul_const y
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [Filter.eventually_ne_atTop (0 : ℕ)] with n hn
  have he : (((n : ℝ) + 1) ^ (c / (n : ℝ)) * y) ^ n = ((n : ℝ) + 1) ^ c * y ^ n := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ c (by exact_mod_cast hn)]
  apply (pow_le_pow_iff_left₀ hx (by positivity) hn).mp
  rw [he]
  exact h n

private lemma diagonal_trace_inequality (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {B : Mat I} (hB : B.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    tr (mpow (diag a * B * diag a) r) ≤ tr (mpow (diag a) r * mpow B r * mpow (diag a) r) := by
  let A := diag a
  have hA : A.PosSemidef := psd_diag a ha
  have hX := mpow_psd (psd_sandwich hA hB) r
  have hY := psd_sandwich (mpow_psd hA r) (mpow_psd hB r)
  apply tensor_pinching_limit (tr_nonneg hX) (tr_nonneg hY) (Fintype.card I)
  intro n
  rw [← tr_copies n hX, ← tr_copies n hY, copies_mpow n (psd_sandwich hA hB),
    copies_mul, copies_mul, copies_mul, copies_mul, copies_mpow n hA, copies_mpow n hB]
  change tr (mpow (copies n (diag a) * copies n B * copies n (diag a)) r) ≤ _
  rw [tensor_diag_multiplicities n a]
  have h := pinching_estimate (multiplicities n) (fun c : I → Fin (n + 1) => ∏ i, a i ^ (c i).val)
    (fun c => Finset.prod_nonneg fun i _ => pow_nonneg (ha i) _) (copies_psd n hB) hr
  have hc : (Fintype.card (I → Fin (n + 1)) : ℝ) ^ r = ((n : ℝ) + 1) ^ ((Fintype.card I : ℝ) * r) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Real.rpow_natCast_mul (by positivity)]
  simpa only [hc] using h

private lemma trace_inequality {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {r : ℝ} (hr : 1 ≤ r) : tr (mpow (A * B * A) r) ≤ tr (mpow A r * mpow B r * mpow A r) := by
  let U := hA.1.eigenvectorUnitary
  let D := diag hA.1.eigenvalues
  let C := conjU (star U) B
  have hD : D.PosSemidef := psd_diag _ hA.eigenvalues_nonneg
  have hC : C.PosSemidef := conjU_psd _ hB
  have hA' : A = conjU U D := spectral hA
  have hB' : conjU U C = B := by simpa only [star_star] using conjU_star_conjU (star U) B
  have h := diagonal_trace_inequality hA.1.eigenvalues hA.eigenvalues_nonneg hC hr
  have hX : A * B * A = conjU U (D * C * D) := by rw [conjU_mul, conjU_mul, hB', ← hA']
  have hY : mpow A r * mpow B r * mpow A r = conjU U (mpow D r * mpow C r * mpow D r) := by
    simp only [conjU_mul, ← mpow_conjU _ hD, ← mpow_conjU _ hC, ← hA', hB']
  rw [hX, mpow_conjU _ (psd_sandwich hD hC), hY, tr_conjU, tr_conjU]
  exact h

end LiebThirringProof

/-- Corollary IV.15 of Mosonyi and Ogawa, arXiv:1309.3228v5. -/
theorem solution {I : Type} [Fintype I] [DecidableEq I] (A B : Mat I)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (alpha : ℝ) (ha : 1 < alpha) :
    tr (supportPower (A * B * A) alpha) ≤
      tr (supportPower A alpha * supportPower B alpha * supportPower A alpha) := by
  simp only [LiebThirringProof.supportPower_eq _ (zero_lt_one.trans ha)]
  exact LiebThirringProof.trace_inequality hA hB ha.le
