-- Prove2me | solution 1 for PrivCapNonAdd.ic_identity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T18:10:06.240954+00:00
-- url     : https://prove2.me/submissions/59160549-95ef-4568-bc30-049e68d18217

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

open PrivCapNonAdd

/-! ## General von Neumann entropy lemmas -/

private lemma negMulLog_mul_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x * y) = x * Real.negMulLog y + Real.negMulLog x * y := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  rcases eq_or_lt_of_le hy with rfl | hy'
  · simp
  simp only [Real.negMulLog, Real.log_mul hx'.ne' hy'.ne']
  ring

private lemma posSemidef_sum {ι α : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_mul_conjTranspose_self {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) : (A * Aᴴ).PosSemidef := by
  have h : A * Aᴴ = A * (1 : Matrix β β ℂ) * Aᴴ := by simp
  rw [h]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

private lemma kron_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [kron, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma entropy_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (X : Matrix β β ℂ) :
    entropy (X.submatrix e e) = entropy X := by
  let φ : Matrix β β ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.submatrix e e
      invFun := fun M => M.submatrix e.symm e.symm
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp e fun k => A (e i) k * B k (e j)).symm
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp
      map_star' := fun M => by
        ext i j
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 2
  exact Equiv.sum_comp e (fun k => (cfc Real.negMulLog X) k k)

private lemma entropy_map_star {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    entropy (X.map star) = entropy X := by
  let φ : Matrix α α ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.map star
      invFun := fun M => M.map star
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j
        simp [Matrix.mul_apply]
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp [Complex.conj_ofReal]
      map_star' := fun M => by
        ext i j
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 1
  simp [Matrix.trace, Matrix.diag, φ, Complex.re_sum]

private lemma entropy_conj_unitary {α : Type} [Fintype α] [DecidableEq α]
    (U : Ud α) (X : Matrix α α ℂ) :
    entropy ((U : Matrix α α ℂ) * X * (U : Matrix α α ℂ)ᴴ) = entropy X := by
  have hUUh : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hUhU : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  let φ : Matrix α α ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => (U : Matrix α α ℂ) * M * (U : Matrix α α ℂ)ᴴ
      invFun := fun M => (U : Matrix α α ℂ)ᴴ * M * (U : Matrix α α ℂ)
      left_inv := fun M => by
        simp [Matrix.mul_assoc, hUhU]
        rw [← Matrix.mul_assoc, hUhU, Matrix.one_mul]
      right_inv := fun M => by
        simp [Matrix.mul_assoc, hUUh]
        rw [← Matrix.mul_assoc, hUUh, Matrix.one_mul]
      map_mul' := fun A B => by
        calc (U : Matrix α α ℂ) * (A * B) * (U : Matrix α α ℂ)ᴴ
            = (U : Matrix α α ℂ) * A * ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * B *
                (U : Matrix α α ℂ)ᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
          _ = ((U : Matrix α α ℂ) * A * (U : Matrix α α ℂ)ᴴ) *
                ((U : Matrix α α ℂ) * B * (U : Matrix α α ℂ)ᴴ) := by simp [Matrix.mul_assoc]
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M => by simp
      map_star' := fun M => by
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 2
  show Matrix.trace ((U : Matrix α α ℂ) * cfc Real.negMulLog X * (U : Matrix α α ℂ)ᴴ) =
    Matrix.trace (cfc Real.negMulLog X)
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]

private lemma entropy_hermitian_eq_shannon {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    entropy X = shannon hX.eigenvalues := by
  unfold entropy shannon
  have hUhU : (hX.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hX.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose, hUhU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma entropy_diagonal_real {α : Type} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    entropy (Matrix.diagonal fun i => (d i : ℂ)) = shannon d := by
  let D : Matrix α α ℂ := Matrix.diagonal fun i => (d i : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  rw [entropy_hermitian_eq_shannon hD]
  unfold shannon
  congr 1
  have hcp1 : D.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hcp2 : D.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ)) := by
    have h1 := hD.charpoly_cfc_eq id
    have hcfc : cfc (id : ℝ → ℝ) D = D := cfc_id ℝ D (ha := hD)
    rw [hcfc] at h1
    simpa using h1
  have hroots : (∏ i : α, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ))).roots =
      (∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ))).roots := by
    rw [← hcp2, hcp1]
  have hne1 : (∏ i : α, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hne2 : (∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ _ hne1, Polynomial.roots_prod _ _ hne2] at hroots
  have hbind : ∀ g : α → ℂ,
      (Finset.univ.val.bind fun i => (Polynomial.X - Polynomial.C (g i)).roots) =
      Finset.univ.val.map g := fun g => by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hbind, hbind] at hroots
  have hms : Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have hre := congr_arg (Multiset.map Complex.re) hroots
    simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hre
  have hsum := congr_arg (fun m => (Multiset.map Real.negMulLog m).sum) hms
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using hsum

private lemma entropy_blockDiag {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (B : ι → Matrix α α ℂ) (hB : ∀ i, (B i).IsHermitian) :
    entropy (fun (p q : ι × α) => if p.1 = q.1 then B p.1 p.2 q.2 else 0) =
      ∑ i, entropy (B i) := by
  let U : Matrix (ι × α) (ι × α) ℂ :=
    fun p q => if p.1 = q.1 then ((hB p.1).eigenvectorUnitary : Matrix α α ℂ) p.2 q.2 else 0
  have hU_mem : U ∈ Matrix.unitaryGroup (ι × α) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨i, a⟩ ⟨j, b⟩
    change ∑ p : ι × α, U (i, a) p * star (U (j, b) p) = (1 : Matrix (ι × α) (ι × α) ℂ) (i, a) (j, b)
    rw [Fintype.sum_prod_type]
    simp only [U, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp only [true_and]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp (hB i).eigenvectorUnitary.2) a) b
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · intro k _ hk; refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  let U' : Ud (ι × α) := ⟨U, hU_mem⟩
  let D : Matrix (ι × α) (ι × α) ℂ :=
    Matrix.diagonal fun p : ι × α => ((hB p.1).eigenvalues p.2 : ℂ)
  let M : Matrix (ι × α) (ι × α) ℂ := fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0
  have hdiag : M = (U' : Matrix _ _ ℂ) * D * (U' : Matrix _ _ ℂ)ᴴ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (if i = j then B i a b else 0) =
      ∑ p : ι × α, (∑ q : ι × α, U (i, a) q * D q p) * star (U (j, b) p)
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hspec := congr_fun (congr_fun (hB i).spectral_theorem a) b
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] at hspec
      rw [hspec, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [U, ↓reduceIte]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun d _ => by
            simp [D, Matrix.diagonal_apply]
        · intro k _ hk; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hk; refine Finset.sum_eq_zero fun c _ => by simp [U, Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hjk : j = k
      · subst hjk
        have hsum0 : ∑ q : ι × α, U (i, a) q * D q (j, c) = 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun d _ => ?_
          by_cases hik' : i = k'
          · subst hik'; simp [U, D, hij]
          · simp [U, hik']
        rw [hsum0, zero_mul]
      · simp [U, hjk]
  change entropy M = ∑ i, entropy (B i)
  rw [hdiag, entropy_conj_unitary U' D, entropy_diagonal_real]
  unfold shannon
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entropy_hermitian_eq_shannon (hB i)]
  rfl

private lemma entropy_smul_pos {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    entropy ((c : ℂ) • X) = c * entropy X + (Real.negMulLog c / Real.log 2) * (Matrix.trace X).re := by
  have hH := hX.isHermitian
  have hU : (c : ℂ) • X = (hH.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    have hspec : X = (hH.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hU, entropy_conj_unitary, entropy_diagonal_real, entropy_hermitian_eq_shannon hH]
  unfold shannon
  have htr : (Matrix.trace X).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  rw [htr]
  have hsum : ∑ i, Real.negMulLog (c * hH.eigenvalues i) =
      c * ∑ i, Real.negMulLog (hH.eigenvalues i) + Real.negMulLog c * ∑ i, hH.eigenvalues i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => negMulLog_mul_nonneg hc (hX.eigenvalues_nonneg i)
  rw [hsum]
  ring

private lemma entropy_kron_pos {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) {Y : Matrix β β ℂ} (hY : Y.PosSemidef) :
    entropy (kron X Y) = (Matrix.trace Y).re * entropy X + (Matrix.trace X).re * entropy Y := by
  have hHX := hX.isHermitian
  have hHY := hY.isHermitian
  let UX := (hHX.eigenvectorUnitary : Matrix α α ℂ)
  let UY := (hHY.eigenvectorUnitary : Matrix β β ℂ)
  have hUV_mem : kron UX UY ∈ Matrix.unitaryGroup (α × β) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kron_conjTranspose]
    change kroneckerMap (· * ·) UX UY * kroneckerMap (· * ·) UXᴴ UYᴴ = 1
    have hUX : UX * UXᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHX.eigenvectorUnitary.2
    have hUY : UY * UYᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHY.eigenvectorUnitary.2
    rw [← Matrix.mul_kronecker_mul, hUX, hUY, Matrix.one_kronecker_one]
  let UV : Ud (α × β) := ⟨kron UX UY, hUV_mem⟩
  have hkron : kron X Y = (UV : Matrix (α × β) (α × β) ℂ) *
      Matrix.diagonal (fun p : α × β => ((hHX.eigenvalues p.1 * hHY.eigenvalues p.2 : ℝ) : ℂ)) *
      (UV : Matrix (α × β) (α × β) ℂ)ᴴ := by
    have hX' : X = UX * Matrix.diagonal (fun i => (hHX.eigenvalues i : ℂ)) * UXᴴ := by
      simpa [UX, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hHX.spectral_theorem
    have hY' : Y = UY * Matrix.diagonal (fun j => (hHY.eigenvalues j : ℂ)) * UYᴴ := by
      simpa [UY, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hHY.spectral_theorem
    conv_lhs => rw [hX', hY']
    have hdiag : Matrix.diagonal (fun p : α × β => ((hHX.eigenvalues p.1 * hHY.eigenvalues p.2 : ℝ) : ℂ)) =
        kroneckerMap (· * ·) (Matrix.diagonal fun i => (hHX.eigenvalues i : ℂ))
          (Matrix.diagonal fun j => (hHY.eigenvalues j : ℂ)) := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
    rw [hdiag]
    change kroneckerMap (· * ·) _ _ =
      kroneckerMap (· * ·) UX UY * _ * (kron UX UY)ᴴ
    rw [kron_conjTranspose]
    change kroneckerMap (· * ·) _ _ =
      kroneckerMap (· * ·) UX UY * kroneckerMap (· * ·) _ _ * kroneckerMap (· * ·) UXᴴ UYᴴ
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rw [hkron, entropy_conj_unitary, entropy_diagonal_real,
    entropy_hermitian_eq_shannon hHX, entropy_hermitian_eq_shannon hHY]
  unfold shannon
  have htrX : (Matrix.trace X).re = ∑ i, hHX.eigenvalues i := by
    rw [hHX.trace_eq_sum_eigenvalues]; simp
  have htrY : (Matrix.trace Y).re = ∑ j, hHY.eigenvalues j := by
    rw [hHY.trace_eq_sum_eigenvalues]; simp
  rw [htrX, htrY, Fintype.sum_prod_type]
  have hsum : ∑ i, ∑ j, Real.negMulLog (hHX.eigenvalues i * hHY.eigenvalues j) =
      (∑ j, hHY.eigenvalues j) * (∑ i, Real.negMulLog (hHX.eigenvalues i)) +
        (∑ i, hHX.eigenvalues i) * (∑ j, Real.negMulLog (hHY.eigenvalues j)) := by
    calc ∑ i, ∑ j, Real.negMulLog (hHX.eigenvalues i * hHY.eigenvalues j)
        = ∑ i, ∑ j, (hHX.eigenvalues i * Real.negMulLog (hHY.eigenvalues j) +
            Real.negMulLog (hHX.eigenvalues i) * hHY.eigenvalues j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            negMulLog_mul_nonneg (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j)
      _ = (∑ i, hHX.eigenvalues i * ∑ j, Real.negMulLog (hHY.eigenvalues j)) +
            (∑ i, Real.negMulLog (hHX.eigenvalues i) * ∑ j, hHY.eigenvalues j) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
  rw [hsum]
  ring

private lemma card_eigenvalues_mul_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) (μ : ℝ) (hμ : μ ≠ 0) :
    (Finset.univ.filter fun i => (posSemidef_mul_conjTranspose_self A).isHermitian.eigenvalues i = μ).card =
    (Finset.univ.filter fun j => (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues j = μ).card := by
  have le_card : ∀ {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
      (M : Matrix γ δ ℂ),
      (Finset.univ.filter fun i => (posSemidef_mul_conjTranspose_self M).isHermitian.eigenvalues i = μ).card ≤
      (Finset.univ.filter fun j => (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues j = μ).card := by
    intro γ δ _ _ _ _ M
    let h1 := (posSemidef_mul_conjTranspose_self M).isHermitian
    let h2 := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
    let S1 := Finset.univ.filter fun i => h1.eigenvalues i = μ
    let S2 := Finset.univ.filter fun j => h2.eigenvalues j = μ
    let V1 : Submodule ℂ (EuclideanSpace ℂ γ) :=
      Submodule.span ℂ (Set.range fun i : S1 => h1.eigenvectorBasis i.1)
    let V2 : Submodule ℂ (EuclideanSpace ℂ δ) :=
      Submodule.span ℂ (Set.range fun j : S2 => h2.eigenvectorBasis j.1)
    have hli1 : LinearIndependent ℂ (fun i : S1 => h1.eigenvectorBasis i.1) :=
      h1.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hli2 : LinearIndependent ℂ (fun j : S2 => h2.eigenvectorBasis j.1) :=
      h2.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hdim1 : Module.finrank ℂ V1 = S1.card := by
      rw [finrank_span_eq_card hli1, Fintype.card_coe]
    have hdim2 : Module.finrank ℂ V2 = S2.card := by
      rw [finrank_span_eq_card hli2, Fintype.card_coe]
    let f : EuclideanSpace ℂ γ →ₗ[ℂ] EuclideanSpace ℂ δ :=
      { toFun := fun v => WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
    let g : EuclideanSpace ℂ δ →ₗ[ℂ] EuclideanSpace ℂ γ :=
      { toFun := fun w => WithLp.toLp 2 (M *ᵥ w.ofLp)
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
    have hfg : ∀ v ∈ V1, g (f v) = (μ : ℂ) • v := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨i, hi⟩, rfl⟩
        have hμi : h1.eigenvalues i = μ := (Finset.mem_filter.mp hi).2
        have heig := h1.mulVec_eigenvectorBasis i
        ext x
        change (M *ᵥ (Mᴴ *ᵥ (h1.eigenvectorBasis i).ofLp)) x = (μ : ℂ) * (h1.eigenvectorBasis i).ofLp x
        rw [Matrix.mulVec_mulVec]
        have := congr_fun heig x
        simpa [hμi, RCLike.ofReal_eq_complex_ofReal] using this
      · simp only [map_zero, smul_zero]
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, smul_add]
      · intro c x _ hx; rw [map_smul, map_smul, hx, smul_comm]
    have hmaps : ∀ v ∈ V1, f v ∈ V2 := by
      intro v hv
      have h1' : (M * Mᴴ) *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
        have := hfg v hv
        ext x
        have hx := congr_fun (congr_arg WithLp.ofLp this) x
        simpa [f, g, Matrix.mulVec_mulVec] using hx
      have hfv_eig : (Mᴴ * M) *ᵥ (f v).ofLp = (μ : ℂ) • (f v).ofLp := by
        change (Mᴴ * M) *ᵥ (Mᴴ *ᵥ v.ofLp) = (μ : ℂ) • (Mᴴ *ᵥ v.ofLp)
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul]
      rw [← h2.eigenvectorBasis.sum_repr (f v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j ∈ S2
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · have hne : h2.eigenvalues j ≠ μ := by simpa [S2] using hj
        have hcoeff : h2.eigenvectorBasis.repr (f v) j = 0 := by
          rw [OrthonormalBasis.repr_apply_apply]
          have hL : inner ℂ (h2.eigenvectorBasis j) (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (f v).ofLp)) =
              (μ : ℂ) * inner ℂ (h2.eigenvectorBasis j) (f v) := by
            rw [hfv_eig]
            have hsmul : WithLp.toLp 2 ((μ : ℂ) • (f v).ofLp) = (μ : ℂ) • f v := rfl
            rw [hsmul, inner_smul_right]
          have hself : inner ℂ (h2.eigenvectorBasis j) (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (f v).ofLp)) =
              inner ℂ (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp)) (f v) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct]
            change ((Mᴴ * M) *ᵥ (f v).ofLp) ⬝ᵥ star (h2.eigenvectorBasis j).ofLp =
              (f v).ofLp ⬝ᵥ star ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp)
            have hstar : star ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp) =
                star (h2.eigenvectorBasis j).ofLp ᵥ* (Mᴴ * M) := by
              ext x
              simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hhy := congr_fun (congr_fun h2.eq y) x
              simp only [Matrix.conjTranspose_apply] at hhy
              rw [hhy, mul_comm]
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hstar, dotProduct_comm]
          have hR : inner ℂ (h2.eigenvectorBasis j) (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (f v).ofLp)) =
              (h2.eigenvalues j : ℂ) * inner ℂ (h2.eigenvectorBasis j) (f v) := by
            rw [hself]
            have heig := h2.mulVec_eigenvectorBasis j
            have heq : WithLp.toLp 2 ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp) =
                (h2.eigenvalues j : ℂ) • h2.eigenvectorBasis j := by
              ext x
              simpa [RCLike.ofReal_eq_complex_ofReal] using congr_fun heig x
            rw [heq, inner_smul_left]
            simp
          have hsub : inner ℂ (h2.eigenvectorBasis j) (f v) *
              ((h2.eigenvalues j : ℂ) - (μ : ℂ)) = 0 := by linear_combination hR.symm.trans hL
          have hneC : (h2.eigenvalues j : ℂ) - (μ : ℂ) ≠ 0 := by
            intro hc; apply hne; exact Complex.ofReal_injective (sub_eq_zero.mp hc)
          exact (mul_eq_zero.mp hsub).resolve_right hneC
        rw [hcoeff, zero_smul]
        exact Submodule.zero_mem _
    let f' : V1 →ₗ[ℂ] V2 := f.restrict hmaps
    have hinj : Function.Injective f' := by
      intro x y hxy
      have h0 : g (f (x.1 - y.1)) = 0 := by
        have : f x.1 = f y.1 := congr_arg Subtype.val hxy
        simp [map_sub, this]
      rw [hfg (x.1 - y.1) (Submodule.sub_mem _ x.2 y.2)] at h0
      have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
      have : x.1 - y.1 = 0 := (smul_eq_zero.mp h0).resolve_left hμC
      exact Subtype.ext (sub_eq_zero.mp this)
    rw [← hdim1, ← hdim2]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  exact le_antisymm (le_card A) (by simpa [Matrix.conjTranspose_conjTranspose] using le_card Aᴴ)

private lemma entropy_mul_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) :
    entropy (A * Aᴴ) = entropy (Aᴴ * A) := by
  let h1 := (posSemidef_mul_conjTranspose_self A).isHermitian
  let h2 := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  rw [entropy_hermitian_eq_shannon h1, entropy_hermitian_eq_shannon h2]
  unfold shannon
  congr 1
  let S : Finset ℝ := (Finset.univ.image h1.eigenvalues) ∪ (Finset.univ.image h2.eigenvalues)
  have hsum1 : ∑ i : α, Real.negMulLog (h1.eigenvalues i) =
      ∑ μ ∈ S, ((Finset.univ.filter fun i => h1.eigenvalues i = μ).card : ℝ) * Real.negMulLog μ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := h1.eigenvalues)
      (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    calc ∑ i ∈ Finset.univ.filter (fun i => h1.eigenvalues i = μ), Real.negMulLog (h1.eigenvalues i)
        = ∑ _i ∈ Finset.univ.filter (fun i => h1.eigenvalues i = μ), Real.negMulLog μ :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  have hsum2 : ∑ j : β, Real.negMulLog (h2.eigenvalues j) =
      ∑ μ ∈ S, ((Finset.univ.filter fun j => h2.eigenvalues j = μ).card : ℝ) * Real.negMulLog μ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := h2.eigenvalues)
      (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    calc ∑ j ∈ Finset.univ.filter (fun j => h2.eigenvalues j = μ), Real.negMulLog (h2.eigenvalues j)
        = ∑ _j ∈ Finset.univ.filter (fun j => h2.eigenvalues j = μ), Real.negMulLog μ :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp
  rw [hsum1, hsum2]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [card_eigenvalues_mul_conjTranspose A μ hμ]

private lemma cfc_sqrt_isHermitian {α : Type} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℂ) : (cfc Real.sqrt X).IsHermitian :=
  cfc_predicate Real.sqrt X

private lemma cfc_sqrt_mul_self {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) :
    cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have hH := hX.isHermitian
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [hH.spectral_theorem]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
    exact Real.mul_self_sqrt (hX.eigenvalues_nonneg i)
  · simp [Matrix.diagonal_apply_ne, h]

private lemma entropy_isometry_conj {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : Matrix β α ℂ) (hL : Lᴴ * L = 1)
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    entropy (L * ρ * Lᴴ) = entropy ρ := by
  let S := cfc Real.sqrt ρ
  have hSH : Sᴴ = S := cfc_sqrt_isHermitian ρ
  have hSS : S * S = ρ := cfc_sqrt_mul_self hρ
  have h1 : L * ρ * Lᴴ = (L * S) * (L * S)ᴴ := by
    rw [Matrix.conjTranspose_mul, hSH, ← Matrix.mul_assoc, Matrix.mul_assoc L S S, hSS]
  have h2 : (L * S)ᴴ * (L * S) = ρ := by
    rw [Matrix.conjTranspose_mul, hSH, Matrix.mul_assoc S Lᴴ, ← Matrix.mul_assoc Lᴴ L S,
      hL, Matrix.one_mul, hSS]
  rw [h1, entropy_mul_conjTranspose, h2]

private lemma entropy_idTensor_purification {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) {ρ : Matrix a2 a2 ℂ} (hρ : ρ.PosSemidef) :
    entropy (idTensor a2 (channelOf V) (purification ρ)) = entropy (complOf V ρ) := by
  let S := cfc Real.sqrt ρ
  have hSH : Sᴴ = S := cfc_sqrt_isHermitian ρ
  have hSS : S * S = ρ := cfc_sqrt_mul_self hρ
  let A : Matrix (a2 × b) e ℂ := fun p ε => ∑ q : a2, V (p.2, ε) q * S q p.1
  have hAAh : A * Aᴴ = idTensor a2 (channelOf V) (purification ρ) := by
    ext ⟨r, b1⟩ ⟨r', b2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, idTensor, channelOf, ptrace2,
      purification, vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun ε _ => ?_
    change (∑ q : a2, V (b1, ε) q * S q r) * star (∑ q' : a2, V (b2, ε) q' * S q' r') =
      ∑ q' : a2, (∑ q : a2, V (b1, ε) q * (S q r * star (S q' r'))) * star (V (b2, ε) q')
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun q _ => by ring
  have hAhA : Aᴴ * A = (complOf V ρ).map star := by
    ext ε ε'
    change ∑ p : a2 × b, star (∑ q : a2, V (p.2, ε) q * S q p.1) *
        (∑ q' : a2, V (p.2, ε') q' * S q' p.1) =
      star (∑ b1 : b, ∑ q' : a2, (∑ q : a2, V (b1, ε) q * ρ q q') * star (V (b1, ε') q'))
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    trans ∑ q' : a2, ∑ q : a2, star (V (b1, ε) q) * V (b1, ε') q' *
        (∑ r : a2, S q' r * star (S q r))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    · refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun q _ => ?_
      have hSprod : ∑ r : a2, S q' r * star (S q r) = ρ q' q := by
        have := congr_fun (congr_fun hSS q') q
        rw [Matrix.mul_apply] at this
        refine (Finset.sum_congr rfl fun r _ => ?_).trans this
        have hSr := congr_fun (congr_fun hSH r) q
        rw [Matrix.conjTranspose_apply] at hSr
        rw [hSr]
      have hρH : star (ρ q q') = ρ q' q := by
        have := congr_fun (congr_fun hρ.isHermitian q') q
        simpa [Matrix.conjTranspose_apply] using this
      rw [hSprod, hρH]
      ring
  rw [← hAAh, entropy_mul_conjTranspose, hAhA, entropy_map_star]

/-! ## Discrete Weyl operator orthogonality and unitarity -/

private lemma weyl_unitary {e : Type} [Fintype e] [DecidableEq e] (pq : e × e) :
    (weyl e pq)ᴴ * weyl e pq = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weyl, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    let i0 : e := (Fintype.equivFin e).symm (Fintype.equivFin e a + Fintype.equivFin e pq.1)
    rw [Finset.sum_eq_single i0]
    · have hi0 : Fintype.equivFin e i0 = Fintype.equivFin e a + Fintype.equivFin e pq.1 := by
        simp [i0]
      simp only [hi0, ↓reduceIte, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I *
            ↑((Fintype.equivFin e pq.2 : ℕ) * (Fintype.equivFin e a : ℕ)) / ↑(Fintype.card e)) +
          2 * ↑Real.pi * Complex.I *
            ↑((Fintype.equivFin e pq.2 : ℕ) * (Fintype.equivFin e a : ℕ)) / ↑(Fintype.card e) = 0 := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [harg, Complex.exp_zero]
    · intro i _ hi
      have hne : Fintype.equivFin e i ≠ Fintype.equivFin e a + Fintype.equivFin e pq.1 := by
        intro hc
        apply hi
        exact (Fintype.equivFin e).injective (by simpa [i0] using hc)
      simp [hne]
    · intro hi0; exact absurd (Finset.mem_univ i0) hi0
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : Fintype.equivFin e i = Fintype.equivFin e a + Fintype.equivFin e pq.1
    · have h2 : Fintype.equivFin e i ≠ Fintype.equivFin e b + Fintype.equivFin e pq.1 := by
        intro hc
        apply hab
        exact (Fintype.equivFin e).injective (add_right_cancel (h1.symm.trans hc))
      simp [h2]
    · simp [h1]

private lemma sum_exp_roots_of_unity {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    ∑ q : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((q : ℕ) * (a : ℕ) : ℕ) / (N : ℂ)) *
      star (Complex.exp (2 * Real.pi * Complex.I * ((q : ℕ) * (b : ℕ) : ℕ) / (N : ℂ))) =
      if a = b then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (N : ℂ))
  have hterm : ∀ q : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((q : ℕ) * (a : ℕ) : ℕ) / (N : ℂ)) *
      star (Complex.exp (2 * Real.pi * Complex.I * ((q : ℕ) * (b : ℕ) : ℕ) / (N : ℂ))) =
      ζ ^ (q : ℕ) := fun q => by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
      Nat.cast_mul]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hab : a = b
  · subst hab
    have hζ : ζ = 1 := by simp [ζ]
    simp [hζ]
  · simp only [hab, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : (a : ℂ) - (b : ℂ) = (k : ℂ) * (N : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ))) =
            (2 * Real.pi * Complex.I) * ((k : ℂ) * (N : ℂ)) := by
          have := congr_arg (· * (N : ℂ)) hk
          rw [div_mul_cancel₀ _ hN0] at this
          linear_combination this
        exact mul_left_cancel₀ hpi hmul
      have hZ : ((a : ℤ) - (b : ℤ)) = k * (N : ℤ) := by
        exact_mod_cast hk'
      have hlt : |(a : ℤ) - (b : ℤ)| < (N : ℤ) := by
        rw [abs_lt]; omega
      have hk0 : k = 0 := by
        by_contra hk0
        have hge : (N : ℤ) ≤ |k * (N : ℤ)| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < N)]
          have : 1 ≤ |k| := Int.one_le_abs hk0
          nlinarith
        rw [← hZ] at hge
        omega
      rw [hk0, zero_mul] at hZ
      exact hab (Fin.ext (by omega))
    rw [geom_sum_eq hζ_ne]
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (N : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    rw [hζN, sub_self, zero_div]

private lemma weyl_ortho {e : Type} [Fintype e] [DecidableEq e] [Nonempty e]
    (i₁ j₁ i₂ j₂ : e) :
    ∑ pq : e × e, weyl e pq i₁ j₁ * star (weyl e pq i₂ j₂) =
      if i₁ = i₂ ∧ j₁ = j₂ then (Fintype.card e : ℂ) else 0 := by
  let φ := Fintype.equivFin e
  have hN : 0 < Fintype.card e := Fintype.card_pos
  rw [Fintype.sum_prod_type]
  let p0 : e := φ.symm (φ i₁ - φ j₁)
  rw [Finset.sum_eq_single p0]
  · have hp0 : Fintype.equivFin e i₁ = Fintype.equivFin e j₁ + Fintype.equivFin e p0 := by
      simp [p0, φ]
    by_cases hp2 : Fintype.equivFin e i₂ = Fintype.equivFin e j₂ + Fintype.equivFin e p0
    · simp only [weyl, hp0, hp2, ↓reduceIte]
      have hsum := sum_exp_roots_of_unity hN (φ j₁) (φ j₂)
      have hreidx : ∑ q : e,
          Complex.exp (2 * Real.pi * Complex.I * ((Fintype.equivFin e q : ℕ) * (Fintype.equivFin e j₁ : ℕ) : ℕ) / (Fintype.card e : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * ((Fintype.equivFin e q : ℕ) * (Fintype.equivFin e j₂ : ℕ) : ℕ) / (Fintype.card e : ℂ))) =
          if φ j₁ = φ j₂ then (Fintype.card e : ℂ) else 0 := by
        rw [← hsum]
        exact Equiv.sum_comp φ (fun q : Fin (Fintype.card e) =>
          Complex.exp (2 * Real.pi * Complex.I * ((q : ℕ) * (φ j₁ : ℕ) : ℕ) / (Fintype.card e : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * ((q : ℕ) * (φ j₂ : ℕ) : ℕ) / (Fintype.card e : ℂ))))
      rw [hreidx]
      by_cases hj : j₁ = j₂
      · subst hj
        have hi : i₁ = i₂ := φ.injective (hp0.trans hp2.symm)
        simp [hi]
      · have hj' : φ j₁ ≠ φ j₂ := fun h => hj (φ.injective h)
        simp [hj, hj']
    · have hnot : ¬ (i₁ = i₂ ∧ j₁ = j₂) := by
        rintro ⟨rfl, rfl⟩; exact hp2 hp0
      simp [weyl, hp0, hp2, hnot]
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    have hne : Fintype.equivFin e i₁ ≠ Fintype.equivFin e j₁ + Fintype.equivFin e p := by
      intro hc; apply hp; apply φ.injective; simp [p0, φ, hc]
    simp [weyl, hne]
  · intro hp0; exact absurd (Finset.mem_univ p0) hp0

/-! ## Modular tensor-channel helpers -/

private lemma avg_ctrlReg_zero {k : ℕ+} {e : Type} [Fintype e] [DecidableEq e] [Nonempty e]
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : e × e → M) :
    ((Fintype.card (CtrlReg k e) : ℂ))⁻¹ • ∑ r : CtrlReg k e, f (r ⟨0, k.pos⟩) =
      ((Fintype.card (e × e) : ℂ))⁻¹ • ∑ j : e × e, f j := by
  let i0 : Fin k := ⟨0, k.pos⟩
  have hfib : ∑ r : CtrlReg k e, f (r i0) =
      ∑ j : e × e, ∑ _r ∈ Finset.univ.filter (fun r : CtrlReg k e => r i0 = j), f j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : CtrlReg k e => r i0)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => by
      rw [(Finset.mem_filter.mp hr).2]
  let Rest := {i : Fin k // i ≠ i0} → e × e
  have hcard_fib : ∀ j : e × e,
      (Finset.univ.filter (fun r : CtrlReg k e => r i0 = j)).card = Fintype.card Rest := fun j => by
    let e_fib : {r : CtrlReg k e // r i0 = j} ≃ Rest :=
      { toFun := fun r i => r.1 i.1
        invFun := fun g => ⟨fun i => if h : i = i0 then j else g ⟨i, h⟩, by simp⟩
        left_inv := fun ⟨r, hr⟩ => by
          apply Subtype.ext; funext i; by_cases h : i = i0
          · subst h; simp [hr]
          · simp [h]
        right_inv := fun g => by funext ⟨i, hi⟩; simp [hi] }
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e_fib
  have hcard_tot : Fintype.card (CtrlReg k e) = Fintype.card (e × e) * Fintype.card Rest := by
    let e_tot : CtrlReg k e ≃ (e × e) × Rest :=
      { toFun := fun r => (r i0, fun i => r i.1)
        invFun := fun p i => if h : i = i0 then p.1 else p.2 ⟨i, h⟩
        left_inv := fun r => by
          funext i; by_cases h : i = i0
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨j, g⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨i, hi⟩; simp [hi] }
    rw [Fintype.card_congr e_tot, Fintype.card_prod]
  rw [hfib]
  simp_rw [Finset.sum_const, hcard_fib, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [← Finset.smul_sum, smul_smul, hcard_tot, Nat.cast_mul, mul_inv]
  have hrest_ne : (Fintype.card Rest : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [mul_assoc, inv_mul_cancel₀ hrest_ne, mul_one]

private noncomputable def gadgetBranchL {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (j : e × e) : Matrix (e × b) a2 ℂ :=
  fun p x₂ => ∑ ε : e, weyl e j p.1 ε * V (p.2, ε) x₂

private lemma gadgetBranchL_isIsometry {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (j : e × e) :
    (gadgetBranchL V j)ᴴ * gadgetBranchL V j = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gadgetBranchL, Fintype.sum_prod_type]
  calc ∑ ε_out : e, ∑ b_out : b,
          star (∑ ε : e, weyl e j ε_out ε * V (b_out, ε) x) *
            (∑ ε' : e, weyl e j ε_out ε' * V (b_out, ε') y)
      = ∑ b_out : b, ∑ ε : e, ∑ ε' : e,
          (∑ ε_out : e, star (weyl e j ε_out ε) * weyl e j ε_out ε') *
            star (V (b_out, ε) x) * V (b_out, ε') y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b_out _ => ?_
        simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε _ => ?_
        refine Finset.sum_congr rfl fun ε_out _ => by ring
    _ = ∑ b_out : b, ∑ ε : e, star (V (b_out, ε) x) * V (b_out, ε) y := by
        refine Finset.sum_congr rfl fun b_out _ => Finset.sum_congr rfl fun ε _ => ?_
        have hW : ∀ ε', ∑ ε_out : e, star (weyl e j ε_out ε) * weyl e j ε_out ε' =
            if ε = ε' then 1 else 0 := fun ε' => by
          have := congr_fun (congr_fun (weyl_unitary j) ε) ε'
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        simp_rw [hW]
        simp
    _ = (1 : Matrix a2 a2 ℂ) x y := by
        have := congr_fun (congr_fun hV x) y
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] using this

private lemma trace_gadgetBranchL_mul {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (ρ : Matrix a2 a2 ℂ) (j j' : e × e) :
    Matrix.trace (gadgetBranchL V j * ρ * (gadgetBranchL V j')ᴴ) =
      Matrix.trace (weyl e j * complOf V ρ * (weyl e j')ᴴ) := by
  let L := gadgetBranchL V j
  let L' := gadgetBranchL V j'
  have h1 : Matrix.trace (L * ρ * L'ᴴ) = Matrix.trace (L'ᴴ * L * ρ) :=
    Matrix.trace_mul_cycle _ _ _
  have h2 : Matrix.trace (weyl e j * complOf V ρ * (weyl e j')ᴴ) =
      Matrix.trace ((weyl e j')ᴴ * weyl e j * complOf V ρ) :=
    Matrix.trace_mul_cycle _ _ _
  rw [h1, h2]
  have hL : L'ᴴ * L = Vᴴ * kron (1 : Matrix b b ℂ) ((weyl e j')ᴴ * weyl e j) * V := by
    ext x y
    simp only [L, L', gadgetBranchL, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kron, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    calc ∑ ε_out : e, ∑ b_out : b,
            star (∑ ε' : e, weyl e j' ε_out ε' * V (b_out, ε') x) *
              (∑ ε : e, weyl e j ε_out ε * V (b_out, ε) y)
        = ∑ b_out : b, ∑ ε : e, ∑ ε' : e,
            star (V (b_out, ε') x) * (∑ ε_out : e, star (weyl e j' ε_out ε') * weyl e j ε_out ε) *
              V (b_out, ε) y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b_out _ => ?_
          simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε' _ => ?_
          refine Finset.sum_congr rfl fun ε_out _ => by ring
      _ = ∑ b_out : b, ∑ ε : e,
            (∑ b' : b, ∑ ε' : e, star (V (b', ε') x) *
              ((if b' = b_out then 1 else 0) * ∑ ε_out : e, star (weyl e j' ε_out ε') * weyl e j ε_out ε)) *
              V (b_out, ε) y := by
          refine Finset.sum_congr rfl fun b_out _ => Finset.sum_congr rfl fun ε _ => ?_
          rw [Finset.sum_eq_single b_out]
          · simp [Finset.sum_mul]
          · intro b' _ hb'; simp [hb']
          · intro hb; exact absurd (Finset.mem_univ b_out) hb
  rw [hL, Matrix.mul_assoc, ← Matrix.trace_mul_cycle]
  have htr : Matrix.trace (kron (1 : Matrix b b ℂ) ((weyl e j')ᴴ * weyl e j) * (V * ρ * Vᴴ)) =
      Matrix.trace ((weyl e j')ᴴ * weyl e j * complOf V ρ) := by
    let W : Matrix e e ℂ := (weyl e j')ᴴ * weyl e j
    let X : Matrix (b × e) (b × e) ℂ := V * ρ * Vᴴ
    change Matrix.trace (kron (1 : Matrix b b ℂ) W * X) = Matrix.trace (W * ptrace1 X)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ptrace1, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε1 _ => ?_
    have hb : ∀ b1 : b,
        ∑ b2 : b, ∑ ε2 : e,
          ((if b1 = b2 then (1 : ℂ) else 0) * W ε1 ε2) * X (b2, ε2) (b1, ε1) =
        ∑ ε2 : e, W ε1 ε2 * X (b1, ε2) (b1, ε1) := fun b1 => by
      rw [Finset.sum_eq_single b1]
      · simp
      · intro b2 _ hb2; simp [Ne.symm hb2]
      · intro hb; exact absurd (Finset.mem_univ b1) hb
    refine (Finset.sum_congr rfl fun b1 _ => hb b1).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε2 _ => ?_
    rw [← Finset.mul_sum]
  simpa [Matrix.mul_assoc] using htr

private lemma weyl_twirl_branchL {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e] [Nonempty e]
    (V : Matrix (b × e) a2 ℂ) (ρ : Matrix a2 a2 ℂ) :
    ((Fintype.card (e × e) : ℂ))⁻¹ • ∑ j : e × e, gadgetBranchL V j * ρ * (gadgetBranchL V j)ᴴ =
      kron (((Fintype.card e : ℂ))⁻¹ • (1 : Matrix e e ℂ)) (channelOf V ρ) := by
  ext ⟨ε1, b1⟩ ⟨ε2, b2⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    gadgetBranchL, kron, Matrix.kroneckerMap_apply, Matrix.one_apply, channelOf, ptrace2,
    smul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_inv]
  have hsum : ∑ j : e × e, ∑ y : a2, (∑ x : a2, (∑ ε : e, weyl e j ε1 ε * V (b1, ε) x) * ρ x y) *
        star (∑ ε' : e, weyl e j ε2 ε' * V (b2, ε') y) =
      ∑ ε : e, ∑ ε' : e, (∑ j : e × e, weyl e j ε1 ε * star (weyl e j ε2 ε')) *
        (∑ y : a2, (∑ x : a2, V (b1, ε) x * ρ x y) * star (V (b2, ε') y)) := by
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    trans ∑ ε : e, ∑ ε' : e, ∑ y : a2, ∑ x : a2, ∑ j : e × e,
      weyl e j ε1 ε * star (weyl e j ε2 ε') * (V (b1, ε) x * ρ x y * star (V (b2, ε') y))
    · trans ∑ j : e × e, ∑ ε : e, ∑ ε' : e, ∑ y : a2, ∑ x : a2,
        weyl e j ε1 ε * star (weyl e j ε2 ε') * (V (b1, ε) x * ρ x y * star (V (b2, ε') y))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans ∑ y : a2, ∑ ε' : e, ∑ x : a2, ∑ ε : e,
          weyl e j ε1 ε * star (weyl e j ε2 ε') * (V (b1, ε) x * ρ x y * star (V (b2, ε') y))
        · refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun ε' _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun ε _ => by ring
        trans ∑ y : a2, ∑ ε : e, ∑ ε' : e, ∑ x : a2,
          weyl e j ε1 ε * star (weyl e j ε2 ε') * (V (b1, ε) x * ρ x y * star (V (b2, ε') y))
        · refine Finset.sum_congr rfl fun y _ => ?_
          trans ∑ ε' : e, ∑ ε : e, ∑ x : a2,
            weyl e j ε1 ε * star (weyl e j ε2 ε') * (V (b1, ε) x * ρ x y * star (V (b2, ε') y))
          · refine Finset.sum_congr rfl fun ε' _ => Finset.sum_comm
          exact Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ε' _ => ?_
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  simp_rw [weyl_ortho]
  by_cases hε : ε1 = ε2
  · subst hε
    simp only [true_and, ↓reduceIte, mul_one]
    have hcard_ne : (Fintype.card e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hdiag : ∑ ε : e, ∑ ε' : e, (if ε = ε' then (Fintype.card e : ℂ) else 0) *
        (∑ y : a2, (∑ x : a2, V (b1, ε) x * ρ x y) * star (V (b2, ε') y)) =
        (Fintype.card e : ℂ) * ∑ ε : e, ∑ y : a2,
          (∑ x : a2, V (b1, ε) x * ρ x y) * star (V (b2, ε) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => by simp
    rw [hdiag]
    field_simp [hcard_ne]
  · simp [hε]

private lemma channelOf_isoTensor_kron {a1 a2 b1 b2 e1 e2 : Type}
    [Fintype a1] [DecidableEq a1] [Fintype a2] [DecidableEq a2]
    [Fintype b1] [DecidableEq b1] [Fintype b2] [DecidableEq b2]
    [Fintype e1] [DecidableEq e1] [Fintype e2] [DecidableEq e2]
    (V1 : Matrix (b1 × e1) a1 ℂ) (V2 : Matrix (b2 × e2) a2 ℂ)
    (X : Matrix a1 a1 ℂ) (Y : Matrix a2 a2 ℂ) :
    channelOf (isoTensor V1 V2) (kron X Y) = kron (channelOf V1 X) (channelOf V2 Y) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [channelOf, ptrace2, isoTensor, kron, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  simp only [star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y2 _ => ?_
  trans ∑ x2 : a2, ∑ y1 : a1, ∑ x1 : a1,
    V1 (i1, k1) x1 * X x1 y1 * star (V1 (j1, k1) y1) *
      (V2 (i2, k2) x2 * Y x2 y2 * star (V2 (j2, k2) y2))
  · trans ∑ y1 : a1, ∑ x2 : a2, ∑ x1 : a1,
      V1 (i1, k1) x1 * X x1 y1 * star (V1 (j1, k1) y1) *
        (V2 (i2, k2) x2 * Y x2 y2 * star (V2 (j2, k2) y2))
    · refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x1 _ => by ring
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun x1 _ => by ring

private lemma complOf_isoTensor_kron {a1 a2 b1 b2 e1 e2 : Type}
    [Fintype a1] [DecidableEq a1] [Fintype a2] [DecidableEq a2]
    [Fintype b1] [DecidableEq b1] [Fintype b2] [DecidableEq b2]
    [Fintype e1] [DecidableEq e1] [Fintype e2] [DecidableEq e2]
    (V1 : Matrix (b1 × e1) a1 ℂ) (V2 : Matrix (b2 × e2) a2 ℂ)
    (X : Matrix a1 a1 ℂ) (Y : Matrix a2 a2 ℂ) :
    complOf (isoTensor V1 V2) (kron X Y) = kron (complOf V1 X) (complOf V2 Y) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [complOf, ptrace1, isoTensor, kron, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  simp only [star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y2 _ => ?_
  trans ∑ x2 : a2, ∑ y1 : a1, ∑ x1 : a1,
    V1 (k1, i1) x1 * X x1 y1 * star (V1 (k1, j1) y1) *
      (V2 (k2, i2) x2 * Y x2 y2 * star (V2 (k2, j2) y2))
  · trans ∑ y1 : a1, ∑ x2 : a2, ∑ x1 : a1,
      V1 (k1, i1) x1 * X x1 y1 * star (V1 (k1, j1) y1) *
        (V2 (k2, i2) x2 * Y x2 y2 * star (V2 (k2, j2) y2))
    · refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x1 _ => by ring
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun x1 _ => by ring

private lemma channelOf_sum {a b e ι : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (s : Finset ι) (f : ι → Matrix a a ℂ) :
    channelOf V (∑ i ∈ s, f i) = ∑ i ∈ s, channelOf V (f i) := by
  ext i j
  simp only [channelOf, ptrace2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]

private lemma channelOf_smul {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (c : ℂ) (X : Matrix a a ℂ) :
    channelOf V (c • X) = c • channelOf V X := by
  ext i j
  simp [channelOf, ptrace2, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]

private lemma complOf_sum {a b e ι : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (s : Finset ι) (f : ι → Matrix a a ℂ) :
    complOf V (∑ i ∈ s, f i) = ∑ i ∈ s, complOf V (f i) := by
  ext i j
  simp only [complOf, ptrace1, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]

private lemma complOf_smul {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (c : ℂ) (X : Matrix a a ℂ) :
    complOf V (c • X) = c • complOf V X := by
  ext i j
  simp [complOf, ptrace1, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]

private lemma maxEntInput_eq_sum {a1 a2 : Type} [Fintype a1] [DecidableEq a1]
    [Fintype a2] [DecidableEq a2] (ρ : Matrix a2 a2 ℂ) :
    maxEntInput ρ = ((Fintype.card a1 : ℂ))⁻¹ •
      ∑ x : a1, ∑ y : a1, kron (kron (Matrix.single x y 1) ρ) (Matrix.single x y 1) := by
  ext ⟨⟨x1, x2⟩, cx⟩ ⟨⟨y1, y2⟩, cy⟩
  simp only [maxEntInput, Matrix.smul_apply, Matrix.sum_apply, kron, Matrix.kroneckerMap_apply,
    Matrix.single, smul_eq_mul]
  rw [Finset.sum_eq_single x1]
  · rw [Finset.sum_eq_single y1]
    · by_cases h1 : x1 = cx <;> by_cases h2 : y1 = cy <;> simp [h1, h2]
    · intro y _ hy; simp [hy]
    · intro hy; exact absurd (Finset.mem_univ y1) hy
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro hx; exact absurd (Finset.mem_univ x1) hx

private lemma channelOf_erasureIso_single {c : Type} [Fintype c] [DecidableEq c]
    (c₀ x y : c) (c1 c2 : c) (f1 f2 : Fin 2) :
    channelOf (erasureIso c c₀) (Matrix.single x y 1) (c1, f1) (c2, f2) =
    if f1 ≠ f2 then 0
    else if f1 = 0 then (if c1 = x ∧ c2 = y then (2 : ℂ)⁻¹ else 0)
    else (if x = y ∧ c1 = c₀ ∧ c2 = c₀ then (2 : ℂ)⁻¹ else 0) := by
  have hsqrt2 : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, this]
  simp only [channelOf, ptrace2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
    Matrix.of_apply, erasureIso, Fintype.sum_prod_type]
  have hxy : ∀ (fe : Fin 2) (ce : c),
      ∑ y' : c, (∑ x' : c,
        ((Real.sqrt 2 : ℂ)⁻¹ *
          ((if c1 = x' ∧ f1 = 0 ∧ fe = 0 ∧ ce = c₀ then 1 else 0) +
           (if c1 = c₀ ∧ f1 = 1 ∧ fe = 1 ∧ ce = x' then 1 else 0))) *
        (if x = x' ∧ y = y' then 1 else 0)) *
      star ((Real.sqrt 2 : ℂ)⁻¹ *
        ((if c2 = y' ∧ f2 = 0 ∧ fe = 0 ∧ ce = c₀ then 1 else 0) +
         (if c2 = c₀ ∧ f2 = 1 ∧ fe = 1 ∧ ce = y' then 1 else 0))) =
      (2 : ℂ)⁻¹ *
        (((if c1 = x ∧ f1 = 0 ∧ fe = 0 ∧ ce = c₀ then 1 else 0) +
          (if c1 = c₀ ∧ f1 = 1 ∧ fe = 1 ∧ ce = x then 1 else 0)) *
         star ((if c2 = y ∧ f2 = 0 ∧ fe = 0 ∧ ce = c₀ then 1 else 0) +
          (if c2 = c₀ ∧ f2 = 1 ∧ fe = 1 ∧ ce = y then 1 else 0))) := fun fe ce => by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp only [and_self, ↓reduceIte, mul_one, star_mul]
        rw [← hsqrt2]; ring
      · intro x' _ hx'; simp [Ne.symm hx']
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro y' _ hy'; rw [Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hy'], zero_mul]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  simp_rw [hxy, Fin.sum_univ_two]
  fin_cases f1 <;> fin_cases f2
  · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.zero_eta, Fin.isValue, zero_ne_one,
      false_and, and_false, add_zero, true_and]
    rw [Finset.sum_eq_single c₀]
    · by_cases h1 : c1 = x <;> by_cases h2 : c2 = y <;> simp [h1, h2]
    · intro ce _ hce; simp [hce]
    · intro hc; exact absurd (Finset.mem_univ c₀) hc
  · simp
  · simp
  · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one,
      false_and, and_false, zero_add, true_and]
    rw [Finset.sum_eq_single x]
    · by_cases hxy' : x = y <;> by_cases h1 : c1 = c₀ <;> by_cases h2 : c2 = c₀ <;>
        simp [hxy', h1, h2, eq_comm]
    · intro ce _ _; simp
    · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma complOf_erasureIso_single {c : Type} [Fintype c] [DecidableEq c]
    (c₀ x y : c) (f1 f2 : Fin 2) (c1 c2 : c) :
    complOf (erasureIso c c₀) (Matrix.single x y 1) (f1, c1) (f2, c2) =
    if f1 ≠ f2 then 0
    else if f1 = 0 then (if x = y ∧ c1 = c₀ ∧ c2 = c₀ then (2 : ℂ)⁻¹ else 0)
    else (if c1 = x ∧ c2 = y then (2 : ℂ)⁻¹ else 0) := by
  have hsqrt2 : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, this]
  simp only [complOf, ptrace1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
    Matrix.of_apply, erasureIso, Fintype.sum_prod_type]
  have hxy : ∀ (co : c) (fo : Fin 2),
      ∑ y' : c, (∑ x' : c,
        ((Real.sqrt 2 : ℂ)⁻¹ *
          ((if co = x' ∧ fo = 0 ∧ f1 = 0 ∧ c1 = c₀ then 1 else 0) +
           (if co = c₀ ∧ fo = 1 ∧ f1 = 1 ∧ c1 = x' then 1 else 0))) *
        (if x = x' ∧ y = y' then 1 else 0)) *
      star ((Real.sqrt 2 : ℂ)⁻¹ *
        ((if co = y' ∧ fo = 0 ∧ f2 = 0 ∧ c2 = c₀ then 1 else 0) +
         (if co = c₀ ∧ fo = 1 ∧ f2 = 1 ∧ c2 = y' then 1 else 0))) =
      (2 : ℂ)⁻¹ *
        (((if co = x ∧ fo = 0 ∧ f1 = 0 ∧ c1 = c₀ then 1 else 0) +
          (if co = c₀ ∧ fo = 1 ∧ f1 = 1 ∧ c1 = x then 1 else 0)) *
         star ((if co = y ∧ fo = 0 ∧ f2 = 0 ∧ c2 = c₀ then 1 else 0) +
          (if co = c₀ ∧ fo = 1 ∧ f2 = 1 ∧ c2 = y then 1 else 0))) := fun co fo => by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp only [and_self, ↓reduceIte, mul_one, star_mul]
        rw [← hsqrt2]; ring
      · intro x' _ hx'; simp [Ne.symm hx']
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro y' _ hy'; rw [Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hy'], zero_mul]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  simp_rw [hxy, Fin.sum_univ_two]
  fin_cases f1 <;> fin_cases f2
  · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.zero_eta, Fin.isValue, zero_ne_one,
      false_and, and_false, add_zero, true_and]
    rw [Finset.sum_eq_single x]
    · by_cases hxy' : x = y <;> by_cases h1 : c1 = c₀ <;> by_cases h2 : c2 = c₀ <;>
        simp [hxy', h1, h2]
    · intro co _ hco; simp [hco]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp
  · simp
  · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one,
      false_and, and_false, zero_add, true_and]
    rw [Finset.sum_eq_single c₀]
    · by_cases h1 : c1 = x <;> by_cases h2 : c2 = y <;> simp [h1, h2]
    · intro co _ hco; simp [hco]
    · intro hc; exact absurd (Finset.mem_univ c₀) hc

private lemma channelOf_gadgetIso_single {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (k : ℕ+) (U : Ud (CtrlReg k e))
    (x y : CtrlReg k e) (ρ : Matrix a2 a2 ℂ) (p1 p2 : e × b) :
    channelOf (gadgetIso V k U) (kron (Matrix.single x y 1) ρ) p1 p2 =
    ∑ r : CtrlReg k e, (U : Matrix _ _ ℂ) r x * star ((U : Matrix _ _ ℂ) r y) *
      (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2 := by
  simp only [channelOf, ptrace2, Matrix.mul_apply, Matrix.conjTranspose_apply, gadgetIso, kron,
    Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    rw [Finset.sum_eq_single x]
    · simp only [and_self, ↓reduceIte, one_mul, star_mul, gadgetBranchL]
      let u : ℂ := (U : Matrix _ _ ℂ) r x * star ((U : Matrix _ _ ℂ) r y)
      let c : ℂ := star (∑ ε : e, weyl e (r ⟨0, k.pos⟩) p2.1 ε * V (p2.2, ε) y2)
      rw [Finset.sum_mul]
      trans ∑ x2 : a2, u * (((∑ ε : e, weyl e (r ⟨0, k.pos⟩) p1.1 ε * V (p1.2, ε) x2) * ρ x2 y2) * c)
      · refine Finset.sum_congr rfl fun x2 _ => by simp only [u, c]; ring
      · rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro x1 _ hx1; refine Finset.sum_eq_zero fun x2 _ => by simp [Ne.symm hx1]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro y1 _ hy1
    refine Finset.sum_eq_zero fun y2 _ => ?_
    have h0 : ∑ x1 : CtrlReg k e, ∑ x2 : a2,
        ((U : Matrix _ _ ℂ) r x1 * ∑ ε : e, weyl e (r ⟨0, k.pos⟩) p1.1 ε * V (p1.2, ε) x2) *
          ((if x = x1 ∧ y = y1 then (1 : ℂ) else 0) * ρ x2 y2) = 0 :=
      Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => by simp [Ne.symm hy1]
    rw [h0, zero_mul]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma complOf_gadgetIso_single {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (k : ℕ+) (U : Ud (CtrlReg k e))
    (x y : CtrlReg k e) (ρ : Matrix a2 a2 ℂ) (r1 r2 : CtrlReg k e) :
    complOf (gadgetIso V k U) (kron (Matrix.single x y 1) ρ) r1 r2 =
    (U : Matrix _ _ ℂ) r1 x * star ((U : Matrix _ _ ℂ) r2 y) *
      Matrix.trace (gadgetBranchL V (r1 ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r2 ⟨0, k.pos⟩))ᴴ) := by
  simp only [complOf, ptrace1, Matrix.mul_apply, Matrix.conjTranspose_apply, gadgetIso, kron,
    Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    rw [Finset.sum_eq_single x]
    · simp only [and_self, ↓reduceIte, one_mul, star_mul, gadgetBranchL]
      let u : ℂ := (U : Matrix _ _ ℂ) r1 x * star ((U : Matrix _ _ ℂ) r2 y)
      let c : ℂ := star (∑ ε : e, weyl e (r2 ⟨0, k.pos⟩) ε1 ε * V (b1, ε) y2)
      rw [Finset.sum_mul]
      trans ∑ x2 : a2, u * (((∑ ε : e, weyl e (r1 ⟨0, k.pos⟩) ε1 ε * V (b1, ε) x2) * ρ x2 y2) * c)
      · refine Finset.sum_congr rfl fun x2 _ => by simp only [u, c]; ring
      · rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro x1 _ hx1; refine Finset.sum_eq_zero fun x2 _ => by simp [Ne.symm hx1]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro y1 _ hy1
    refine Finset.sum_eq_zero fun y2 _ => ?_
    have h0 : ∑ x1 : CtrlReg k e, ∑ x2 : a2,
        ((U : Matrix _ _ ℂ) r1 x1 * ∑ ε : e, weyl e (r1 ⟨0, k.pos⟩) ε1 ε * V (b1, ε) x2) *
          ((if x = x1 ∧ y = y1 then (1 : ℂ) else 0) * ρ x2 y2) = 0 :=
      Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => by simp [Ne.symm hy1]
    rw [h0, zero_mul]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-! ## Explicit block formulas directly on `channelOf (isoTensor ...)` and `complOf (isoTensor ...)` -/

private lemma tensor_out_apply {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (k : ℕ+) (c₀ : CtrlReg k e) (ρ : Matrix a2 a2 ℂ)
    (U : Ud (CtrlReg k e))
    (p1 p2 : e × b) (c1 c2 : CtrlReg k e) (f1 f2 : Fin 2) :
    channelOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)
      (p1, (c1, f1)) (p2, (c2, f2)) =
    if f1 ≠ f2 then 0
    else if f1 = 0 then
      (2 : ℂ)⁻¹ * (((Fintype.card (CtrlReg k e) : ℂ))⁻¹ *
        ∑ r : CtrlReg k e, (U : Matrix _ _ ℂ) r c1 * star ((U : Matrix _ _ ℂ) r c2) *
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2)
    else
      if c1 = c₀ ∧ c2 = c₀ then
        (2 : ℂ)⁻¹ * (((Fintype.card (CtrlReg k e) : ℂ))⁻¹ *
          ∑ r : CtrlReg k e,
            (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2)
      else 0 := by
  let A1 := CtrlReg k e
  have hUUh : (U : Matrix A1 A1 ℂ) * (U : Matrix A1 A1 ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  rw [maxEntInput_eq_sum, channelOf_smul, channelOf_sum]
  simp_rw [channelOf_sum, channelOf_isoTensor_kron]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  change ((Fintype.card A1 : ℂ))⁻¹ * ∑ x : A1, ∑ y : A1,
      channelOf (gadgetIso V k U) (kron (Matrix.single x y 1) ρ) p1 p2 *
      channelOf (erasureIso A1 c₀) (Matrix.single x y 1) (c1, f1) (c2, f2) = _
  have hterm : ∀ x y : A1,
      channelOf (gadgetIso V k U) (kron (Matrix.single x y 1) ρ) p1 p2 *
      channelOf (erasureIso A1 c₀) (Matrix.single x y 1) (c1, f1) (c2, f2) =
      (∑ r : A1, (U : Matrix _ _ ℂ) r x * star ((U : Matrix _ _ ℂ) r y) *
        (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2) *
      (if f1 ≠ f2 then 0
        else if f1 = 0 then (if c1 = x ∧ c2 = y then (2 : ℂ)⁻¹ else 0)
        else (if x = y ∧ c1 = c₀ ∧ c2 = c₀ then (2 : ℂ)⁻¹ else 0)) := fun x y => by
    rw [channelOf_gadgetIso_single, channelOf_erasureIso_single]
  have hsum_eq : ∑ x : A1, ∑ y : A1,
      channelOf (gadgetIso V k U) (kron (Matrix.single x y 1) ρ) p1 p2 *
      channelOf (erasureIso A1 c₀) (Matrix.single x y 1) (c1, f1) (c2, f2) =
      ∑ x : A1, ∑ y : A1,
      (∑ r : A1, (U : Matrix _ _ ℂ) r x * star ((U : Matrix _ _ ℂ) r y) *
        (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2) *
      (if f1 ≠ f2 then 0
        else if f1 = 0 then (if c1 = x ∧ c2 = y then (2 : ℂ)⁻¹ else 0)
        else (if x = y ∧ c1 = c₀ ∧ c2 = c₀ then (2 : ℂ)⁻¹ else 0)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
  rw [hsum_eq]
  by_cases hf : f1 ≠ f2
  · simp [hf]
  · simp only [hf, ↓reduceIte]
    by_cases hf0 : f1 = 0
    · simp only [hf0, ↓reduceIte]
      rw [Finset.sum_eq_single c1]
      · rw [Finset.sum_eq_single c2]
        · simp only [and_self, ↓reduceIte]
          ring
        · intro y _ hy; simp [Ne.symm hy]
        · intro hc; exact absurd (Finset.mem_univ c2) hc
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      · intro hc; exact absurd (Finset.mem_univ c1) hc
    · simp only [hf0, ↓reduceIte]
      by_cases hc : c1 = c₀ ∧ c2 = c₀
      · rcases hc with ⟨rfl, rfl⟩
        simp only [and_self, and_true, ↓reduceIte]
        have hdiag : ∑ x : A1, ∑ y : A1,
            (∑ r : A1, (U : Matrix A1 A1 ℂ) r x * star ((U : Matrix A1 A1 ℂ) r y) *
              (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2) *
            (if x = y then (2 : ℂ)⁻¹ else 0) =
            (2 : ℂ)⁻¹ * ∑ r : A1,
              (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2 := by
          have hy : ∀ x : A1, ∑ y : A1,
              (∑ r : A1, (U : Matrix A1 A1 ℂ) r x * star ((U : Matrix A1 A1 ℂ) r y) *
                (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2) *
              (if x = y then (2 : ℂ)⁻¹ else 0) =
              (2 : ℂ)⁻¹ * ∑ r : A1, (U : Matrix A1 A1 ℂ) r x * star ((U : Matrix A1 A1 ℂ) r x) *
                (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) p1 p2 := fun x => by
            rw [Finset.sum_eq_single x]
            · simp [mul_comm]
            · intro y _ hy; simp [Ne.symm hy]
            · intro hx; exact absurd (Finset.mem_univ x) hx
          simp_rw [hy, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_mul]
          have hU1 : ∑ x : A1, (U : Matrix A1 A1 ℂ) r x * star ((U : Matrix A1 A1 ℂ) r x) = 1 := by
            have := congr_fun (congr_fun hUUh r) r
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
          rw [hU1, one_mul]
        rw [hdiag]
        ring
      · simp [hc]

private lemma tensor_comp_apply {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e)
    (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) (U : Ud (CtrlReg k e))
    (r1 r2 : CtrlReg k e) (f1 f2 : Fin 2) (c1 c2 : CtrlReg k e) :
    complOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)
      (r1, (f1, c1)) (r2, (f2, c2)) =
    if f1 ≠ f2 then 0
    else if f1 = 0 then
      if r1 = r2 ∧ c1 = c₀ ∧ c2 = c₀ then
        (2 : ℂ)⁻¹ * ((Fintype.card (CtrlReg k e) : ℂ))⁻¹
      else 0
    else
      (2 : ℂ)⁻¹ * (((Fintype.card (CtrlReg k e) : ℂ))⁻¹ *
        ((U : Matrix _ _ ℂ) r1 c1 * star ((U : Matrix _ _ ℂ) r2 c2) *
          Matrix.trace (weyl e (r1 ⟨0, k.pos⟩) * complOf V ρ * (weyl e (r2 ⟨0, k.pos⟩))ᴴ))) := by
  let A1 := CtrlReg k e
  have hUUh : (U : Matrix A1 A1 ℂ) * (U : Matrix A1 A1 ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  rw [maxEntInput_eq_sum, complOf_smul, complOf_sum]
  simp_rw [complOf_sum, complOf_isoTensor_kron]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  change ((Fintype.card A1 : ℂ))⁻¹ * ∑ x : A1, ∑ y : A1,
      complOf (gadgetIso V k U) (kron (Matrix.single x y 1) ρ) r1 r2 *
      complOf (erasureIso A1 c₀) (Matrix.single x y 1) (f1, c1) (f2, c2) = _
  have hsum_eq : ∑ x : A1, ∑ y : A1,
      complOf (gadgetIso V k U) (kron (Matrix.single x y 1) ρ) r1 r2 *
      complOf (erasureIso A1 c₀) (Matrix.single x y 1) (f1, c1) (f2, c2) =
      ∑ x : A1, ∑ y : A1,
      ((U : Matrix _ _ ℂ) r1 x * star ((U : Matrix _ _ ℂ) r2 y) *
        Matrix.trace (gadgetBranchL V (r1 ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r2 ⟨0, k.pos⟩))ᴴ)) *
      (if f1 ≠ f2 then 0
        else if f1 = 0 then (if x = y ∧ c1 = c₀ ∧ c2 = c₀ then (2 : ℂ)⁻¹ else 0)
        else (if c1 = x ∧ c2 = y then (2 : ℂ)⁻¹ else 0)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [complOf_gadgetIso_single, complOf_erasureIso_single]
  rw [hsum_eq]
  by_cases hf : f1 ≠ f2
  · simp [hf]
  · simp only [hf, ↓reduceIte]
    by_cases hf0 : f1 = 0
    · simp only [hf0, ↓reduceIte]
      by_cases hc : c1 = c₀ ∧ c2 = c₀
      · rcases hc with ⟨rfl, rfl⟩
        simp only [and_self, and_true, ↓reduceIte]
        have hy : ∀ x : A1, ∑ y : A1,
            ((U : Matrix A1 A1 ℂ) r1 x * star ((U : Matrix A1 A1 ℂ) r2 y) *
              Matrix.trace (gadgetBranchL V (r1 ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r2 ⟨0, k.pos⟩))ᴴ)) *
            (if x = y then (2 : ℂ)⁻¹ else 0) =
            (2 : ℂ)⁻¹ * ((U : Matrix A1 A1 ℂ) r1 x * star ((U : Matrix A1 A1 ℂ) r2 x) *
              Matrix.trace (gadgetBranchL V (r1 ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r2 ⟨0, k.pos⟩))ᴴ)) := fun x => by
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro y _ hy; simp [Ne.symm hy]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        simp_rw [hy, ← Finset.mul_sum, ← Finset.sum_mul]
        have hU : ∑ x : A1, (U : Matrix A1 A1 ℂ) r1 x * star ((U : Matrix A1 A1 ℂ) r2 x) =
            if r1 = r2 then 1 else 0 := by
          have := congr_fun (congr_fun hUUh r1) r2
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        rw [hU]
        by_cases hr : r1 = r2
        · subst hr
          have htr : Matrix.trace (gadgetBranchL V (r1 ⟨0, k.pos⟩) * ρ *
              (gadgetBranchL V (r1 ⟨0, k.pos⟩))ᴴ) = 1 := by
            rw [Matrix.trace_mul_cycle, gadgetBranchL_isIsometry V hV, Matrix.one_mul, hρ.2]
          simp only [and_self, ↓reduceIte, one_mul, htr, mul_one]
          ring
        · simp [hr]
      · have hnot : ¬ (r1 = r2 ∧ c1 = c₀ ∧ c2 = c₀) := fun ⟨_, h1, h2⟩ => hc ⟨h1, h2⟩
        simp [hc, hnot]
    · simp only [hf0, ↓reduceIte]
      rw [Finset.sum_eq_single c1]
      · rw [Finset.sum_eq_single c2]
        · simp only [and_self, ↓reduceIte, trace_gadgetBranchL_mul]
          ring
        · intro y _ hy; simp [Ne.symm hy]
        · intro hc; exact absurd (Finset.mem_univ c2) hc
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      · intro hc; exact absurd (Finset.mem_univ c1) hc

/-! ## Positivity, traces, and entropies of the four blocks -/

private lemma card_pos_entropy_uniform {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] :
    entropy (((Fintype.card α : ℂ))⁻¹ • (1 : Matrix α α ℂ)) = Real.logb 2 (Fintype.card α) := by
  have hdiag : ((Fintype.card α : ℂ))⁻¹ • (1 : Matrix α α ℂ) =
      Matrix.diagonal (fun _ : α => (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag, entropy_diagonal_real]
  unfold shannon Real.logb
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  simp [Real.negMulLog, Real.log_inv]

private lemma entropy_single_one {α : Type} [Fintype α] [DecidableEq α] (a₀ : α) :
    entropy (Matrix.single a₀ a₀ (1 : ℂ)) = 0 := by
  have hdiag : Matrix.single a₀ a₀ (1 : ℂ) =
      Matrix.diagonal (fun i : α => ((if i = a₀ then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; by_cases ha : i = a₀
      · subst ha; simp [Matrix.single_apply]
      · simp [ha, Ne.symm ha, Matrix.single_apply]
    · simp [h, Matrix.single_apply]
      intro h1 h2; exact h (h1.symm.trans h2)
  rw [hdiag, entropy_diagonal_real]
  unfold shannon
  have hzero : ∑ i : α, Real.negMulLog (if i = a₀ then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i = a₀ <;> simp [h]
  rw [hzero, zero_div]

private lemma posSemidef_single_one {α : Type} [Fintype α] [DecidableEq α] (a₀ : α) :
    (Matrix.single a₀ a₀ (1 : ℂ)).PosSemidef := by
  let v : α → ℂ := fun i => if i = a₀ then 1 else 0
  have heq : Matrix.single a₀ a₀ (1 : ℂ) = vecMulVec v (star v) := by
    ext i j
    by_cases hi : i = a₀ <;> by_cases hj : j = a₀
    · subst hi hj; simp [v, Matrix.single_apply, vecMulVec_apply, Pi.star_apply]
    · subst hi; simp [v, hj, Ne.symm hj, Matrix.single_apply, vecMulVec_apply, Pi.star_apply]
    · subst hj; simp [v, hi, Ne.symm hi, Matrix.single_apply, vecMulVec_apply, Pi.star_apply]
    · simp [v, hi, hj, Ne.symm hi, Ne.symm hj, Matrix.single_apply, vecMulVec_apply, Pi.star_apply]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star v

private lemma posSemidef_uniform {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] :
    (((Fintype.card α : ℂ))⁻¹ • (1 : Matrix α α ℂ)).PosSemidef := by
  have hnonneg : (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have := (Matrix.PosSemidef.one (n := α) (R := ℂ)).smul
    (a := ((Fintype.card α : ℝ)⁻¹ : ℂ)) (by exact_mod_cast hnonneg)
  simpa using this

private lemma posSemidef_channelOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) {ρ : Matrix a a ℂ} (hρ : ρ.PosSemidef) :
    (channelOf V ρ).PosSemidef := by
  let M : e → Matrix b a ℂ := fun ε b1 x => V (b1, ε) x
  have hsum : channelOf V ρ = ∑ ε : e, M ε * ρ * (M ε)ᴴ := by
    ext b1 b2
    simp only [channelOf, ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [hsum]
  exact posSemidef_sum _ _ fun ε _ => hρ.mul_mul_conjTranspose_same _

private lemma posSemidef_complOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) {ρ : Matrix a a ℂ} (hρ : ρ.PosSemidef) :
    (complOf V ρ).PosSemidef := by
  let M : b → Matrix e a ℂ := fun b1 ε x => V (b1, ε) x
  have hsum : complOf V ρ = ∑ b1 : b, M b1 * ρ * (M b1)ᴴ := by
    ext ε1 ε2
    simp only [complOf, ptrace1, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [hsum]
  exact posSemidef_sum _ _ fun b1 _ => hρ.mul_mul_conjTranspose_same _

private lemma posSemidef_maxEntInput {a1 a2 : Type} [Fintype a1] [DecidableEq a1]
    [Fintype a2] [DecidableEq a2] [Nonempty a1] {ρ : Matrix a2 a2 ℂ} (hρ : ρ.PosSemidef) :
    (maxEntInput (a1 := a1) ρ).PosSemidef := by
  let v : a1 × a1 → ℂ := fun p => if p.1 = p.2 then ((Real.sqrt (Fintype.card a1) : ℝ) : ℂ)⁻¹ else 0
  have hΦ : (vecMulVec v (star v)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hprod := hΦ.kronecker hρ
  let eIn : ((a1 × a2) × a1) ≃ ((a1 × a1) × a2) :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hsub : maxEntInput ρ = (kroneckerMap (· * ·) (vecMulVec v (star v)) ρ).submatrix eIn eIn := by
    ext ⟨⟨x1, x2⟩, cx⟩ ⟨⟨y1, y2⟩, cy⟩
    simp only [maxEntInput, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      vecMulVec_apply, Pi.star_apply, eIn, v]
    have hsq : (((Real.sqrt (Fintype.card a1) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (Fintype.card a1) : ℝ) : ℂ)⁻¹) = (Fintype.card a1 : ℂ)⁻¹ := by
      have : (Real.sqrt (Fintype.card a1) : ℂ) * (Real.sqrt (Fintype.card a1) : ℂ) =
          (Fintype.card a1 : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
      rw [← mul_inv, this]
    by_cases h1 : x1 = cx <;> by_cases h2 : y1 = cy <;> simp [h1, h2, hsq]
  rw [hsub]
  exact hprod.submatrix eIn

private lemma trace_channelOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) (ρ : Matrix a a ℂ) :
    Matrix.trace (channelOf V ρ) = Matrix.trace ρ := by
  have h1 : Matrix.trace (channelOf V ρ) = Matrix.trace (V * ρ * Vᴴ) := by
    simp [channelOf, ptrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

private lemma trace_complOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) (ρ : Matrix a a ℂ) :
    Matrix.trace (complOf V ρ) = Matrix.trace ρ := by
  have h1 : Matrix.trace (complOf V ρ) = Matrix.trace (V * ρ * Vᴴ) := by
    simp only [complOf, ptrace1, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

private lemma entropy_out0 {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e)
    (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) (U : Ud (CtrlReg k e)) :
    entropy ((2 : ℂ) • flagBlockOut
      (channelOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)) 0) =
      Real.logb 2 (Fintype.card (CtrlReg k e)) + entropy ρ := by
  let A1 := CtrlReg k e
  have : Nonempty A1 := ⟨c₀⟩
  let Um : Matrix A1 A1 ℂ := U
  have hUT_mem : Umᵀ ∈ Matrix.unitaryGroup A1 ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    ext i j
    have := congr_fun (congr_fun hUhU j) i
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply, mul_comm, eq_comm] using this
  have W_mem : kron (1 : Matrix (e × b) (e × b) ℂ) Umᵀ ∈ Matrix.unitaryGroup ((e × b) × A1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kron_conjTranspose]
    change kroneckerMap (· * ·) (1 : Matrix (e × b) (e × b) ℂ) Umᵀ *
      kroneckerMap (· * ·) (1 : Matrix (e × b) (e × b) ℂ)ᴴ Umᵀᴴ = 1
    have hUTh : Umᵀ * Umᵀᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUT_mem
    rw [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, hUTh, Matrix.one_kronecker_one]
  let W : Ud ((e × b) × A1) := ⟨kron 1 Umᵀ, W_mem⟩
  let B : A1 → Matrix (e × b) (e × b) ℂ := fun r =>
    ((Fintype.card A1 : ℂ))⁻¹ • (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ)
  let D : Matrix ((e × b) × A1) ((e × b) × A1) ℂ :=
    fun p q => if p.2 = q.2 then B p.2 p.1 q.1 else 0
  have heq : (2 : ℂ) • flagBlockOut
      (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 0 =
      (W : Matrix _ _ ℂ) * D * (W : Matrix _ _ ℂ)ᴴ := by
    ext ⟨p1, c1⟩ ⟨p2, c2⟩
    simp only [Matrix.smul_apply, flagBlockOut, smul_eq_mul]
    rw [tensor_out_apply]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
    rw [← mul_assoc, h2, one_mul, Finset.mul_sum]
    change _ = ∑ q : (e × b) × A1, (∑ q' : (e × b) × A1, (W : Matrix _ _ ℂ) (p1, c1) q' * D q' q) *
        star ((W : Matrix _ _ ℂ) (p2, c2) q)
    rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single p2]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p1]
      · rw [Finset.sum_eq_single r]
        · simp only [W, D, B, kron, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, one_mul, Um]
          ring
        · intro r'' _ hr''; simp [D, hr'']
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro p'' _ hp''; refine Finset.sum_eq_zero fun r'' _ => by
          simp [W, kron, Matrix.kroneckerMap_apply, Ne.symm hp'']
      · intro hp; exact absurd (Finset.mem_univ p1) hp
    · intro p' _ hp'; refine Finset.sum_eq_zero fun r' _ => by
        simp [W, kron, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hp']
    · intro hp; exact absurd (Finset.mem_univ p2) hp
  rw [heq, entropy_conj_unitary]
  let BD : Matrix (A1 × (e × b)) (A1 × (e × b)) ℂ :=
    fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0
  have hDswap : D = BD.submatrix (Equiv.prodComm (e × b) A1) (Equiv.prodComm (e × b) A1) := by
    ext ⟨p1, r1⟩ ⟨p2, r2⟩; rfl
  rw [hDswap, entropy_submatrix]
  have hB_psd : ∀ r : A1, (B r).PosSemidef := fun r => by
    have hLρ := hρ.1.mul_mul_conjTranspose_same (gadgetBranchL V (r ⟨0, k.pos⟩))
    have hnonneg : (0 : ℝ) ≤ (Fintype.card A1 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    simpa [B] using hLρ.smul (a := ((Fintype.card A1 : ℝ)⁻¹ : ℂ)) (by exact_mod_cast hnonneg)
  rw [entropy_blockDiag B (fun r => (hB_psd r).isHermitian)]
  have hB_ent : ∀ r : A1, entropy (B r) =
      (Fintype.card A1 : ℝ)⁻¹ * (entropy ρ + Real.logb 2 (Fintype.card A1)) := fun r => by
    have hLρ := hρ.1.mul_mul_conjTranspose_same (gadgetBranchL V (r ⟨0, k.pos⟩))
    have htr : Matrix.trace (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ *
        (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) = 1 := by
      rw [Matrix.trace_mul_cycle, gadgetBranchL_isIsometry V hV, Matrix.one_mul, hρ.2]
    have hnonneg : (0 : ℝ) ≤ (Fintype.card A1 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsmul := entropy_smul_pos hLρ hnonneg
    have hIso := entropy_isometry_conj (gadgetBranchL V (r ⟨0, k.pos⟩))
      (gadgetBranchL_isIsometry V hV _) hρ.1
    change entropy (((Fintype.card A1 : ℂ))⁻¹ • _) = _
    rw [show ((Fintype.card A1 : ℂ))⁻¹ = (((Fintype.card A1 : ℝ)⁻¹ : ℝ) : ℂ) by simp]
    rw [hsmul, hIso, htr]
    simp only [Complex.one_re, mul_one, Real.negMulLog, Real.log_inv, Real.logb]
    ring
  simp_rw [hB_ent]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : (Fintype.card A1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hcard_ne]
  ring

private lemma entropy_env0 {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e)
    (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) (U : Ud (CtrlReg k e)) :
    entropy ((2 : ℂ) • flagBlockEnv
      (complOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)) 0) =
      Real.logb 2 (Fintype.card (CtrlReg k e)) := by
  let A1 := CtrlReg k e
  have : Nonempty A1 := ⟨c₀⟩
  have heq : (2 : ℂ) • flagBlockEnv
      (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 0 =
      kron (((Fintype.card A1 : ℂ))⁻¹ • (1 : Matrix A1 A1 ℂ)) (Matrix.single c₀ c₀ 1) := by
    ext ⟨r1, c1⟩ ⟨r2, c2⟩
    simp only [Matrix.smul_apply, flagBlockEnv, smul_eq_mul, kron, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply]
    rw [tensor_comp_apply V hV k c₀ ρ hρ U]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
    by_cases hr : r1 = r2 <;> by_cases h1 : c1 = c₀ <;> by_cases h2c : c2 = c₀
    · subst hr h1 h2c
      simp only [and_self, ↓reduceIte, mul_one]
      rw [← mul_assoc, h2, one_mul]
    · simp [hr, h1, h2c, Ne.symm h2c]
    · simp [hr, h1, h2c, Ne.symm h1]
    · simp [hr, h1, h2c, Ne.symm h1]
    · simp [hr, h1, h2c]
    · simp [hr, h1, h2c]
    · simp [hr, h1, h2c]
    · simp [hr, h1, h2c]
  rw [heq, entropy_kron_pos posSemidef_uniform (posSemidef_single_one c₀)]
  have htr1 : (Matrix.trace (Matrix.single c₀ c₀ (1 : ℂ))).re = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.single]
  rw [htr1, one_mul, entropy_single_one, mul_zero, add_zero, card_pos_entropy_uniform]

private lemma entropy_out1 {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e)
    (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) (U : Ud (CtrlReg k e)) :
    entropy ((2 : ℂ) • flagBlockOut
      (channelOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)) 1) =
      Real.logb 2 (Fintype.card e) + entropy (channelOf V ρ) := by
  let A1 := CtrlReg k e
  have : Nonempty e := ⟨(c₀ ⟨0, k.pos⟩).1⟩
  have heq : (2 : ℂ) • flagBlockOut
      (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 1 =
      kron (kron (((Fintype.card e : ℂ))⁻¹ • (1 : Matrix e e ℂ)) (channelOf V ρ))
        (Matrix.single c₀ c₀ 1) := by
    ext ⟨p1, c1⟩ ⟨p2, c2⟩
    simp only [Matrix.smul_apply, flagBlockOut, smul_eq_mul, kron, Matrix.kroneckerMap_apply,
      Matrix.single]
    rw [tensor_out_apply]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, one_ne_zero]
    by_cases hc : c1 = c₀ ∧ c2 = c₀
    · rcases hc with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
      rw [← mul_assoc, h2, one_mul]
      have havg := congr_fun (congr_fun
        (avg_ctrlReg_zero (k := k) (e := e)
          (fun j => gadgetBranchL V j * ρ * (gadgetBranchL V j)ᴴ)) p1) p2
      have htwirl := congr_fun (congr_fun (weyl_twirl_branchL V ρ) p1) p2
      have hcomb := havg.trans htwirl
      simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kron,
        Matrix.kroneckerMap_apply] using hcomb
    · simp only [hc, ↓reduceIte, mul_zero]
      have hnot' : ¬ (c₀ = c1 ∧ c₀ = c2) := fun ⟨h1, h2⟩ => hc ⟨h1.symm, h2.symm⟩
      simp [hnot']
  have h1_psd : (kron (((Fintype.card e : ℂ))⁻¹ • (1 : Matrix e e ℂ)) (channelOf V ρ)).PosSemidef :=
    posSemidef_uniform.kronecker (posSemidef_channelOf V hρ.1)
  rw [heq, entropy_kron_pos h1_psd (posSemidef_single_one c₀)]
  have htr_s : (Matrix.trace (Matrix.single c₀ c₀ (1 : ℂ))).re = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.single]
  rw [htr_s, one_mul, entropy_single_one, mul_zero, add_zero]
  rw [entropy_kron_pos posSemidef_uniform (posSemidef_channelOf V hρ.1)]
  have htr_u : (Matrix.trace (((Fintype.card e : ℂ))⁻¹ • (1 : Matrix e e ℂ))).re = 1 := by
    have hne : (Fintype.card e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [Matrix.trace_smul, Matrix.trace_one, hne]
  have htr_c : (Matrix.trace (channelOf V ρ)).re = 1 := by
    rw [trace_channelOf V hV ρ, hρ.2]; simp
  rw [htr_u, htr_c, one_mul, one_mul, card_pos_entropy_uniform]

private lemma entropy_env1 {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e)
    (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) (U : Ud (CtrlReg k e)) :
    entropy ((2 : ℂ) • flagBlockEnv
      (complOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)) 1) =
      Real.logb 2 (Fintype.card e) + entropy (complOf V ρ) := by
  let A1 := CtrlReg k e
  have : Nonempty A1 := ⟨c₀⟩
  have : Nonempty e := ⟨(c₀ ⟨0, k.pos⟩).1⟩
  let τ := complOf V ρ
  have hτ_psd : τ.PosSemidef := posSemidef_complOf V hρ.1
  let S := cfc Real.sqrt τ
  have hSH : Sᴴ = S := cfc_sqrt_isHermitian τ
  have hSS : S * S = τ := cfc_sqrt_mul_self hτ_psd
  let Um : Matrix A1 A1 ℂ := U
  have hUUh : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  let B : Matrix (A1 × A1) (e × e) ℂ := fun p q =>
    ((Real.sqrt (Fintype.card A1) : ℝ) : ℂ)⁻¹ * Um p.1 p.2 *
      (weyl e (p.1 ⟨0, k.pos⟩) * S) q.1 q.2
  have hsqrtA1 : (((Real.sqrt (Fintype.card A1) : ℝ) : ℂ)⁻¹) *
      star (((Real.sqrt (Fintype.card A1) : ℝ) : ℂ)⁻¹) = ((Fintype.card A1 : ℂ))⁻¹ := by
    have : (Real.sqrt (Fintype.card A1) : ℂ) * (Real.sqrt (Fintype.card A1) : ℂ) =
        (Fintype.card A1 : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, this]
  have hBBh : (2 : ℂ) • flagBlockEnv
      (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 1 = B * Bᴴ := by
    ext ⟨r1, c1⟩ ⟨r2, c2⟩
    simp only [Matrix.smul_apply, flagBlockEnv, smul_eq_mul]
    rw [tensor_comp_apply V hV k c₀ ρ hρ U]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, one_ne_zero]
    have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
    rw [← mul_assoc, h2, one_mul]
    have htr : ∑ ε1 : e, ∑ ε2 : e,
        (weyl e (r1 ⟨0, k.pos⟩) * S) ε1 ε2 * star ((weyl e (r2 ⟨0, k.pos⟩) * S) ε1 ε2) =
        Matrix.trace (weyl e (r1 ⟨0, k.pos⟩) * τ * (weyl e (r2 ⟨0, k.pos⟩))ᴴ) := by
      let X1 : Matrix e e ℂ := weyl e (r1 ⟨0, k.pos⟩) * S
      let X2 : Matrix e e ℂ := weyl e (r2 ⟨0, k.pos⟩) * S
      have hM : X1 * X2ᴴ = weyl e (r1 ⟨0, k.pos⟩) * τ * (weyl e (r2 ⟨0, k.pos⟩))ᴴ := by
        simp only [X1, X2, Matrix.conjTranspose_mul, hSH, ← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (weyl e (r1 ⟨0, k.pos⟩)) S S, hSS]
      rw [← hM]
      change ∑ ε1 : e, ∑ ε2 : e, X1 ε1 ε2 * star (X2 ε1 ε2) = Matrix.trace (X1 * X2ᴴ)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← htr]
    change _ = ∑ q : e × e, B (r1, c1) q * star (B (r2, c2) q)
    rw [Fintype.sum_prod_type]
    calc (Fintype.card A1 : ℂ)⁻¹ * (Um r1 c1 * star (Um r2 c2) *
          ∑ ε1 : e, ∑ ε2 : e,
            (weyl e (r1 ⟨0, k.pos⟩) * S) ε1 ε2 * star ((weyl e (r2 ⟨0, k.pos⟩) * S) ε1 ε2))
        = ∑ ε1 : e, ∑ ε2 : e,
            ((((Real.sqrt (Fintype.card A1) : ℝ) : ℂ)⁻¹) *
              star (((Real.sqrt (Fintype.card A1) : ℝ) : ℂ)⁻¹)) *
            (Um r1 c1 * star (Um r2 c2) *
              ((weyl e (r1 ⟨0, k.pos⟩) * S) ε1 ε2 * star ((weyl e (r2 ⟨0, k.pos⟩) * S) ε1 ε2))) := by
          rw [hsqrtA1, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ε1 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ ε1 : e, ∑ ε2 : e, B (r1, c1) (ε1, ε2) * star (B (r2, c2) (ε1, ε2)) := by
          refine Finset.sum_congr rfl fun ε1 _ => Finset.sum_congr rfl fun ε2 _ => by
            simp only [B, star_mul]; ring
  have hBhB : Bᴴ * B = kron (((Fintype.card e : ℂ))⁻¹ • (1 : Matrix e e ℂ)) τ := by
    ext ⟨ε1, ε2⟩ ⟨ε1', ε2'⟩
    change ∑ p : A1 × A1, star (B p (ε1, ε2)) * B p (ε1', ε2') =
      (((Fintype.card e : ℂ))⁻¹ * (if ε1 = ε1' then 1 else 0)) * τ ε2 ε2'
    rw [Fintype.sum_prod_type]
    have hsum_c : ∀ r : A1,
        ∑ c : A1, star (B (r, c) (ε1, ε2)) * B (r, c) (ε1', ε2') =
        (Fintype.card A1 : ℂ)⁻¹ *
          (star ((weyl e (r ⟨0, k.pos⟩) * S) ε1 ε2) * (weyl e (r ⟨0, k.pos⟩) * S) ε1' ε2') := fun r => by
      have hnorm : ∑ c : A1, Um r c * star (Um r c) = 1 := by
        have := congr_fun (congr_fun hUUh r) r
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      calc ∑ c : A1, star (B (r, c) (ε1, ε2)) * B (r, c) (ε1', ε2')
          = ((((Real.sqrt (Fintype.card A1) : ℝ) : ℂ)⁻¹) *
              star (((Real.sqrt (Fintype.card A1) : ℝ) : ℂ)⁻¹)) *
            (∑ c : A1, Um r c * star (Um r c)) *
            (star ((weyl e (r ⟨0, k.pos⟩) * S) ε1 ε2) * (weyl e (r ⟨0, k.pos⟩) * S) ε1' ε2') := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by simp only [B, star_mul]; ring
        _ = _ := by rw [hsqrtA1, hnorm, mul_one]
    have hsum_r : ∑ r : A1, ∑ c : A1, star (B (r, c) (ε1, ε2)) * B (r, c) (ε1', ε2') =
        ∑ r : A1, (Fintype.card A1 : ℂ)⁻¹ *
          (star ((weyl e (r ⟨0, k.pos⟩) * S) ε1 ε2) * (weyl e (r ⟨0, k.pos⟩) * S) ε1' ε2') :=
      Finset.sum_congr rfl fun r _ => hsum_c r
    rw [hsum_r, ← Finset.mul_sum]
    have havg := avg_ctrlReg_zero (k := k) (e := e) (M := ℂ)
      (fun j => star ((weyl e j * S) ε1 ε2) * (weyl e j * S) ε1' ε2')
    simp only [smul_eq_mul] at havg
    rw [havg]
    have hweyl : ∑ j : e × e, star ((weyl e j * S) ε1 ε2) * (weyl e j * S) ε1' ε2' =
        (if ε1 = ε1' then (Fintype.card e : ℂ) else 0) * τ ε2 ε2' := by
      simp only [Matrix.mul_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ j : e × e, ∑ a' : e, ∑ a : e,
              star (S a ε2) * star (weyl e j ε1 a) * (weyl e j ε1' a' * S a' ε2')
          = ∑ a : e, ∑ a' : e, (∑ j : e × e, weyl e j ε1' a' * star (weyl e j ε1 a)) *
              (star (S a ε2) * S a' ε2') := by
            trans ∑ j : e × e, ∑ a : e, ∑ a' : e,
              weyl e j ε1' a' * star (weyl e j ε1 a) * (star (S a ε2) * S a' ε2')
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.sum_mul]
        _ = (if ε1 = ε1' then (Fintype.card e : ℂ) else 0) * ∑ a : e, star (S a ε2) * S a ε2' := by
            simp_rw [weyl_ortho]
            by_cases hε : ε1 = ε1'
            · subst hε
              simp only [true_and, ↓reduceIte]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by simp [eq_comm]
            · have hε' : ε1' ≠ ε1 := Ne.symm hε
              simp [hε, hε']
        _ = (if ε1 = ε1' then (Fintype.card e : ℂ) else 0) * τ ε2 ε2' := by
            congr 1
            have := congr_fun (congr_fun hSS ε2) ε2'
            rw [Matrix.mul_apply] at this
            refine (Finset.sum_congr rfl fun a _ => ?_).trans this
            have hSa := congr_fun (congr_fun hSH ε2) a
            rw [Matrix.conjTranspose_apply] at hSa
            rw [hSa]
    rw [hweyl, Fintype.card_prod, Nat.cast_mul, mul_inv]
    by_cases hε : ε1 = ε1'
    · subst hε
      have hne : (Fintype.card e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      simp only [↓reduceIte, mul_one]
      field_simp [hne]
    · simp [hε]
  rw [hBBh, entropy_mul_conjTranspose, hBhB, entropy_kron_pos posSemidef_uniform hτ_psd]
  have htr_u : (Matrix.trace (((Fintype.card e : ℂ))⁻¹ • (1 : Matrix e e ℂ))).re = 1 := by
    have hne : (Fintype.card e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [Matrix.trace_smul, Matrix.trace_one, hne]
  have htr_τ : (Matrix.trace τ).re = 1 := by
    rw [trace_complOf V hV ρ, hρ.2]; simp
  rw [htr_u, htr_τ, one_mul, one_mul, card_pos_entropy_uniform]

private lemma trace_two_flagBlockOut {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e)
    (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) (U : Ud (CtrlReg k e)) (f : Fin 2) :
    Matrix.trace ((2 : ℂ) • flagBlockOut
      (channelOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)) f) = 1 := by
  let A1 := CtrlReg k e
  have : Nonempty A1 := ⟨c₀⟩
  have hUUh : (U : Matrix A1 A1 ℂ) * (U : Matrix A1 A1 ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  have hne : (Fintype.card A1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have htrL : ∀ r : A1, Matrix.trace (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ *
      (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) = 1 := fun r => by
    rw [Matrix.trace_mul_cycle, gadgetBranchL_isIsometry V hV, Matrix.one_mul, hρ.2]
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, flagBlockOut, smul_eq_mul,
    Fintype.sum_prod_type]
  fin_cases f
  · have hstep : ∀ ε b1 c1,
        (2 : ℂ) * channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          ((ε, b1), (c1, 0)) ((ε, b1), (c1, 0)) =
        (Fintype.card A1 : ℂ)⁻¹ * ∑ r : A1, (U : Matrix A1 A1 ℂ) r c1 *
          star ((U : Matrix A1 A1 ℂ) r c1) *
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) := by
      intro ε b1 c1
      rw [tensor_out_apply]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      rw [← mul_assoc, h2, one_mul]
    have hstep_sum : ∑ ε : e, ∑ b1 : b, ∑ c1 : A1,
        (2 : ℂ) * channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          ((ε, b1), (c1, 0)) ((ε, b1), (c1, 0)) =
        (Fintype.card A1 : ℂ)⁻¹ * ∑ ε : e, ∑ b1 : b, ∑ c1 : A1, ∑ r : A1,
          (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c1 _ => hstep ε b1 c1
    change ∑ ε : e, ∑ b1 : b, ∑ c1 : A1,
        (2 : ℂ) * channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          ((ε, b1), (c1, 0)) ((ε, b1), (c1, 0)) = 1
    rw [hstep_sum]
    have hsum' : ∑ ε : e, ∑ b1 : b, ∑ c1 : A1, ∑ r : A1,
        (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) =
        (Fintype.card A1 : ℂ) := by
      trans ∑ r : A1, ∑ ε : e, ∑ b1 : b, ∑ c1 : A1,
        (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1)
      · trans ∑ ε : e, ∑ b1 : b, ∑ r : A1, ∑ c1 : A1,
          (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
            (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1)
        · refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
        trans ∑ ε : e, ∑ r : A1, ∑ b1 : b, ∑ c1 : A1,
          (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
            (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1)
        · refine Finset.sum_congr rfl fun ε _ => Finset.sum_comm
        exact Finset.sum_comm
      have hr : ∀ r : A1, ∑ ε : e, ∑ b1 : b, ∑ c1 : A1,
          (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
            (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) = 1 := fun r => by
        have hU1 : ∑ c1 : A1, (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) = 1 := by
          have := congr_fun (congr_fun hUUh r) r
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        calc ∑ ε : e, ∑ b1 : b, ∑ c1 : A1,
              (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
                (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1)
            = ∑ ε : e, ∑ b1 : b,
                (∑ c1 : A1, (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1)) *
                  (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) := by
              refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun b1 _ =>
                (Finset.sum_mul _ _ _).symm
          _ = Matrix.trace (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) := by
              simp_rw [hU1, one_mul]
              simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
          _ = 1 := htrL r
      simp_rw [hr]
      simp
    rw [hsum', inv_mul_cancel₀ hne]
  · have hstep : ∀ ε b1, ∑ c1 : A1,
        (2 : ℂ) * channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          ((ε, b1), (c1, 1)) ((ε, b1), (c1, 1)) =
        (Fintype.card A1 : ℂ)⁻¹ * ∑ r : A1,
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) := by
      intro ε b1
      rw [Finset.sum_eq_single c₀]
      · rw [tensor_out_apply]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, one_ne_zero, and_self]
        rw [← mul_assoc, h2, one_mul]
      · intro c1 _ hc1; rw [tensor_out_apply]; simp [hc1]
      · intro hc; exact absurd (Finset.mem_univ c₀) hc
    have hstep_sum : ∑ ε : e, ∑ b1 : b, ∑ c1 : A1,
        (2 : ℂ) * channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          ((ε, b1), (c1, 1)) ((ε, b1), (c1, 1)) =
        (Fintype.card A1 : ℂ)⁻¹ * ∑ ε : e, ∑ b1 : b, ∑ r : A1,
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b1 _ => hstep ε b1
    change ∑ ε : e, ∑ b1 : b, ∑ c1 : A1,
        (2 : ℂ) * channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          ((ε, b1), (c1, 1)) ((ε, b1), (c1, 1)) = 1
    rw [hstep_sum]
    have hsum : ∑ ε : e, ∑ b1 : b, ∑ r : A1,
        (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1) =
        (Fintype.card A1 : ℂ) := by
      trans ∑ r : A1, Matrix.trace (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ)
      · trans ∑ ε : e, ∑ r : A1, ∑ b1 : b,
          (gadgetBranchL V (r ⟨0, k.pos⟩) * ρ * (gadgetBranchL V (r ⟨0, k.pos⟩))ᴴ) (ε, b1) (ε, b1)
        · refine Finset.sum_congr rfl fun ε _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      simp_rw [htrL]; simp
    rw [hsum, inv_mul_cancel₀ hne]

private lemma trace_two_flagBlockEnv {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e)
    (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) (U : Ud (CtrlReg k e)) (f : Fin 2) :
    Matrix.trace ((2 : ℂ) • flagBlockEnv
      (complOf (isoTensor (gadgetIso V k U) (erasureIso (CtrlReg k e) c₀)) (maxEntInput ρ)) f) = 1 := by
  let A1 := CtrlReg k e
  have : Nonempty A1 := ⟨c₀⟩
  have hUUh : (U : Matrix A1 A1 ℂ) * (U : Matrix A1 A1 ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  have hne : (Fintype.card A1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, flagBlockEnv, smul_eq_mul,
    Fintype.sum_prod_type]
  fin_cases f
  · have hrow : ∀ r : A1, ∑ c1 : A1,
        (2 : ℂ) * complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          (r, (0, c1)) (r, (0, c1)) = (Fintype.card A1 : ℂ)⁻¹ := fun r => by
      rw [Finset.sum_eq_single c₀]
      · rw [tensor_comp_apply V hV k c₀ ρ hρ U]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, and_self]
        rw [← mul_assoc, h2, one_mul]
      · intro c1 _ hc1; rw [tensor_comp_apply V hV k c₀ ρ hρ U]; simp [hc1]
      · intro hc; exact absurd (Finset.mem_univ c₀) hc
    change ∑ r : A1, ∑ c1 : A1,
        (2 : ℂ) * complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          (r, (0, c1)) (r, (0, c1)) = 1
    rw [Finset.sum_congr rfl fun r _ => hrow r]
    simp [hne]
  · have hrow : ∀ r : A1, ∑ c1 : A1,
        (2 : ℂ) * complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          (r, (1, c1)) (r, (1, c1)) = (Fintype.card A1 : ℂ)⁻¹ := fun r => by
      have hpt : ∀ c1 : A1,
          (2 : ℂ) * complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
            (r, (1, c1)) (r, (1, c1)) =
          (Fintype.card A1 : ℂ)⁻¹ * ((U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) *
            Matrix.trace (weyl e (r ⟨0, k.pos⟩) * complOf V ρ * (weyl e (r ⟨0, k.pos⟩))ᴴ)) := fun c1 => by
        rw [tensor_comp_apply V hV k c₀ ρ hρ U]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, one_ne_zero]
        rw [← mul_assoc, h2, one_mul]
      rw [Finset.sum_congr rfl fun c1 _ => hpt c1, ← Finset.mul_sum, ← Finset.sum_mul]
      have hU1 : ∑ c1 : A1, (U : Matrix A1 A1 ℂ) r c1 * star ((U : Matrix A1 A1 ℂ) r c1) = 1 := by
        have := congr_fun (congr_fun hUUh r) r
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      have hW1 : Matrix.trace (weyl e (r ⟨0, k.pos⟩) * complOf V ρ * (weyl e (r ⟨0, k.pos⟩))ᴴ) = 1 := by
        rw [Matrix.trace_mul_cycle, weyl_unitary, Matrix.one_mul, trace_complOf V hV ρ, hρ.2]
      rw [hU1, hW1, mul_one, mul_one]
    change ∑ r : A1, ∑ c1 : A1,
        (2 : ℂ) * complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
          (r, (1, c1)) (r, (1, c1)) = 1
    rw [Finset.sum_congr rfl fun r _ => hrow r]
    simp [hne]

/-! ## Main theorem `ic_identity` -/

theorem solution {a2 b e : Type} [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+)
    (c₀ : CtrlReg k e) (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) :
    branchCohInfo V k c₀ (maxEntInput ρ) 1 =
        entropy (channelOf V ρ) - entropy (idTensor a2 (channelOf V) (purification ρ)) ∧
      branchCohInfo V k c₀ (maxEntInput ρ) 0 = entropy ρ ∧
      ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).cohInfo (maxEntInput ρ) =
        (branchCohInfo V k c₀ (maxEntInput ρ) 1 + branchCohInfo V k c₀ (maxEntInput ρ) 0) / 2 ∧
      ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).cohInfo (maxEntInput ρ) =
        mutualInfoChannel (channelOf V) ρ / 2 := by
  let A1 := CtrlReg k e
  have : Nonempty A1 := ⟨c₀⟩
  have hprob : (((gadget V k).tensor (erasure A1 c₀)).μ.real Set.univ) = 1 := by
    rw [Measure.real, measure_univ]; simp
  have h1 : branchCohInfo V k c₀ (maxEntInput ρ) 1 =
      entropy (channelOf V ρ) - entropy (idTensor a2 (channelOf V) (purification ρ)) := by
    unfold branchCohInfo
    have hconst : ∀ ω : ((gadget V k).tensor (erasure A1 c₀)).Ω,
        entropy ((2 : ℂ) • flagBlockOut
          (((gadget V k).tensor (erasure A1 c₀)).out ω (maxEntInput ρ)) 1) -
        entropy ((2 : ℂ) • flagBlockEnv
          (((gadget V k).tensor (erasure A1 c₀)).comp ω (maxEntInput ρ)) 1) =
        entropy (channelOf V ρ) - entropy (idTensor a2 (channelOf V) (purification ρ)) := fun ω => by
      have ho := entropy_out1 V hV k c₀ ρ hρ ω.1
      have he := entropy_env1 V hV k c₀ ρ hρ ω.1
      have hp := entropy_idTensor_purification V hρ.1
      change entropy ((2 : ℂ) • flagBlockOut
        (channelOf (isoTensor (gadgetIso V k ω.1) (erasureIso A1 c₀)) (maxEntInput ρ)) 1) -
        entropy ((2 : ℂ) • flagBlockEnv
          (complOf (isoTensor (gadgetIso V k ω.1) (erasureIso A1 c₀)) (maxEntInput ρ)) 1) = _
      linarith
    rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const, smul_eq_mul,
      hprob, one_mul]
  have h0 : branchCohInfo V k c₀ (maxEntInput ρ) 0 = entropy ρ := by
    unfold branchCohInfo
    have hconst : ∀ ω : ((gadget V k).tensor (erasure A1 c₀)).Ω,
        entropy ((2 : ℂ) • flagBlockOut
          (((gadget V k).tensor (erasure A1 c₀)).out ω (maxEntInput ρ)) 0) -
        entropy ((2 : ℂ) • flagBlockEnv
          (((gadget V k).tensor (erasure A1 c₀)).comp ω (maxEntInput ρ)) 0) =
        entropy ρ := fun ω => by
      have ho := entropy_out0 V hV k c₀ ρ hρ ω.1
      have he := entropy_env0 V hV k c₀ ρ hρ ω.1
      change entropy ((2 : ℂ) • flagBlockOut
        (channelOf (isoTensor (gadgetIso V k ω.1) (erasureIso A1 c₀)) (maxEntInput ρ)) 0) -
        entropy ((2 : ℂ) • flagBlockEnv
          (complOf (isoTensor (gadgetIso V k ω.1) (erasureIso A1 c₀)) (maxEntInput ρ)) 0) = _
      linarith
    rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const, smul_eq_mul,
      hprob, one_mul]
  have hcoh : ((gadget V k).tensor (erasure A1 c₀)).cohInfo (maxEntInput ρ) =
      (branchCohInfo V k c₀ (maxEntInput ρ) 1 + branchCohInfo V k c₀ (maxEntInput ρ) 0) / 2 := by
    unfold LChannel.cohInfo
    have hpt : ∀ ω : ((gadget V k).tensor (erasure A1 c₀)).Ω,
        entropy (((gadget V k).tensor (erasure A1 c₀)).out ω (maxEntInput ρ)) -
        entropy (((gadget V k).tensor (erasure A1 c₀)).comp ω (maxEntInput ρ)) =
        (entropy (channelOf V ρ) - entropy (idTensor a2 (channelOf V) (purification ρ)) +
          entropy ρ) / 2 := fun ω => by
      change entropy (channelOf (isoTensor (gadgetIso V k ω.1) (erasureIso A1 c₀)) (maxEntInput ρ)) -
        entropy (complOf (isoTensor (gadgetIso V k ω.1) (erasureIso A1 c₀)) (maxEntInput ρ)) = _
      let U : Ud A1 := ω.1
      have hσ_psd : (maxEntInput (a1 := A1) ρ).PosSemidef := posSemidef_maxEntInput hρ.1
      have hOut_psd : (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)).PosSemidef :=
        posSemidef_channelOf _ hσ_psd
      have hEnv_psd : (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)).PosSemidef :=
        posSemidef_complOf _ hσ_psd
      let eOut : ((e × b) × (A1 × Fin 2)) ≃ (Fin 2 × ((e × b) × A1)) :=
        { toFun := fun p => (p.2.2, (p.1, p.2.1))
          invFun := fun q => (q.2.1, (q.2.2, q.1))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      let eEnv : (A1 × (Fin 2 × A1)) ≃ (Fin 2 × (A1 × A1)) :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun q => (q.2.1, (q.1, q.2.2))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      let MOut : Matrix (Fin 2 × ((e × b) × A1)) (Fin 2 × ((e × b) × A1)) ℂ :=
        fun p q => if p.1 = q.1 then
          flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) p.1 p.2 q.2
        else 0
      let MEnv : Matrix (Fin 2 × (A1 × A1)) (Fin 2 × (A1 × A1)) ℂ :=
        fun p q => if p.1 = q.1 then
          flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) p.1 p.2 q.2
        else 0
      have hOut_bd : channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ) =
          MOut.submatrix eOut eOut := by
        ext ⟨p1, ⟨c1, f1⟩⟩ ⟨p2, ⟨c2, f2⟩⟩
        change channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
            (p1, (c1, f1)) (p2, (c2, f2)) =
          if f1 = f2 then
            channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
              (p1, (c1, f1)) (p2, (c2, f1))
          else 0
        by_cases hf : f1 = f2
        · subst hf; simp
        · simp only [hf, ↓reduceIte]
          rw [tensor_out_apply]
          simp [hf]
      have hEnv_bd : complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ) =
          MEnv.submatrix eEnv eEnv := by
        ext ⟨r1, ⟨f1, c1⟩⟩ ⟨r2, ⟨f2, c2⟩⟩
        change complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
            (r1, (f1, c1)) (r2, (f2, c2)) =
          if f1 = f2 then
            complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)
              (r1, (f1, c1)) (r2, (f1, c2))
          else 0
        by_cases hf : f1 = f2
        · subst hf; simp
        · simp only [hf, ↓reduceIte]
          rw [tensor_comp_apply V hV k c₀ ρ hρ U]
          simp [hf]
      have hfbOut_psd : ∀ f : Fin 2,
          (flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f).PosSemidef :=
        fun f => hOut_psd.submatrix (fun p : (e × b) × A1 => (p.1, (p.2, f)))
      have hfbEnv_psd : ∀ f : Fin 2,
          (flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f).PosSemidef :=
        fun f => hEnv_psd.submatrix (fun p : A1 × A1 => (p.1, (f, p.2)))
      have hHout : entropy (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) =
          (entropy ((2 : ℂ) • flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 0) +
           entropy ((2 : ℂ) • flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 1)) / 2 +
          Real.negMulLog (1 / 2) / Real.log 2 * 2 := by
        conv_lhs => rw [hOut_bd]
        rw [entropy_submatrix, entropy_blockDiag _ (fun f => (hfbOut_psd f).isHermitian),
          Fin.sum_univ_two]
        have hstep : ∀ f : Fin 2,
            entropy (flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f) =
            (1 / 2 : ℝ) * entropy ((2 : ℂ) • flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f) +
            Real.negMulLog (1 / 2) / Real.log 2 := fun f => by
          have h2psd : ((2 : ℂ) • flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f).PosSemidef :=
            (hfbOut_psd f).smul (a := (2 : ℂ)) (by norm_num)
          have hscale : flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f =
              ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • flagBlockOut (channelOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f) := by
            rw [smul_smul]; norm_num
          rw [hscale, entropy_smul_pos h2psd (by norm_num), trace_two_flagBlockOut V hV k c₀ ρ hρ U f]
          simp
        rw [hstep 0, hstep 1]
        ring
      have hHenv : entropy (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) =
          (entropy ((2 : ℂ) • flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 0) +
           entropy ((2 : ℂ) • flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) 1)) / 2 +
          Real.negMulLog (1 / 2) / Real.log 2 * 2 := by
        conv_lhs => rw [hEnv_bd]
        rw [entropy_submatrix, entropy_blockDiag _ (fun f => (hfbEnv_psd f).isHermitian),
          Fin.sum_univ_two]
        have hstep : ∀ f : Fin 2,
            entropy (flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f) =
            (1 / 2 : ℝ) * entropy ((2 : ℂ) • flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f) +
            Real.negMulLog (1 / 2) / Real.log 2 := fun f => by
          have h2psd : ((2 : ℂ) • flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f).PosSemidef :=
            (hfbEnv_psd f).smul (a := (2 : ℂ)) (by norm_num)
          have hscale : flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f =
              ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • flagBlockEnv (complOf (isoTensor (gadgetIso V k U) (erasureIso A1 c₀)) (maxEntInput ρ)) f) := by
            rw [smul_smul]; norm_num
          rw [hscale, entropy_smul_pos h2psd (by norm_num), trace_two_flagBlockEnv V hV k c₀ ρ hρ U f]
          simp
        rw [hstep 0, hstep 1]
        ring
      rw [hHout, hHenv, entropy_out0 V hV k c₀ ρ hρ U, entropy_env0 V hV k c₀ ρ hρ U,
        entropy_out1 V hV k c₀ ρ hρ U, entropy_env1 V hV k c₀ ρ hρ U,
        entropy_idTensor_purification V hρ.1]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const, smul_eq_mul,
      hprob, one_mul, h1, h0]
  refine ⟨h1, h0, hcoh, ?_⟩
  rw [hcoh, h1, h0]
  unfold mutualInfoChannel
  ring
