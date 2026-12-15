-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P39.tensor_quotient_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:11:11.266483+00:00
-- url     : https://prove2.me/submissions/8a540aac-0a74-4cf5-86dc-17f361a0943d

import Definitions.hex_2f.hex_f8.Def_QAlgorithms_Papers_Independent_Intakethird100_P39
open scoped BigOperators
open QAlgorithms.Papers.Independent.Intakethird100.P39

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- skew-hermitian -/
def skewS (ι : Type*) [Fintype ι] : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {A | star A = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_setOf_eq] at *
    rw [star_add, hA, hB]; abel
  smul_mem' := by
    intro r A hA
    simp only [Set.mem_setOf_eq] at *
    rw [star_smul, hA]; simp

def hermH (ι : Type*) [Fintype ι] : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {A | star A = A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_setOf_eq] at *
    rw [star_add, hA, hB]
  smul_mem' := by
    intro r A hA
    simp only [Set.mem_setOf_eq] at *
    rw [star_smul, hA]; simp

def fmap (ι : Type*) [Fintype ι] : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ where
  toFun A := A - star A
  map_add' A B := by rw [star_add]; abel
  map_smul' r A := by simp [star_smul, smul_sub]

noncomputable def gmap (ι : Type*) [Fintype ι] : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
  (LinearMap.lsmul ℂ (Matrix ι ι ℂ) Complex.I).restrictScalars ℝ

lemma finrank_matrix_real : Module.finrank ℝ (Matrix ι ι ℂ) = 2 * (Fintype.card ι * Fintype.card ι) := by
  have h := Module.finrank_mul_finrank ℝ ℂ (Matrix ι ι ℂ)
  rw [Module.finrank_matrix, Complex.finrank_real_complex, Module.finrank_self, mul_one] at h
  exact h.symm

lemma finrank_skew : Module.finrank ℝ (skewS ι) = Fintype.card ι * Fintype.card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (fmap ι)
  have hr : LinearMap.range (fmap ι) = skewS ι := by
    ext A
    constructor
    · rintro ⟨B, rfl⟩
      show star (B - star B) = -(B - star B)
      simp
    · intro hA
      refine ⟨(1/2 : ℝ) • A, ?_⟩
      have : star A = -A := hA
      show (1/2:ℝ) • A - star ((1/2:ℝ) • A) = A
      rw [star_smul, this]
      simp only [star_trivial, smul_neg, sub_neg_eq_add]
      rw [← add_smul]; norm_num
  have hk : LinearMap.ker (fmap ι) = hermH ι := by
    ext A
    show A - star A = 0 ↔ star A = A
    rw [sub_eq_zero]; exact eq_comm
  rw [hr, hk, finrank_matrix_real] at h1
  have h2 : Module.finrank ℝ (skewS ι) ≤ Module.finrank ℝ (hermH ι) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (gmap ι).restrict (p := skewS ι) (q := hermH ι) ?_) ?_
    · intro A hA
      have : star A = -A := hA
      show star (Complex.I • A) = Complex.I • A
      rw [star_smul, this]; simp
    · intro A B hAB
      have := congrArg Subtype.val hAB
      simp [gmap] at this
      exact this
  have h3 : Module.finrank ℝ (hermH ι) ≤ Module.finrank ℝ (skewS ι) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (gmap ι).restrict (p := hermH ι) (q := skewS ι) ?_) ?_
    · intro A hA
      have : star A = A := hA
      show star (Complex.I • A) = -(Complex.I • A)
      rw [star_smul, this]; simp
    · intro A B hAB
      have := congrArg Subtype.val hAB
      simp [gmap] at this
      exact this
  omega
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def trIm (ι : Type*) [Fintype ι] : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun A := (Matrix.trace A).im
  map_add' A B := by simp [Matrix.trace_add]
  map_smul' r A := by simp [Matrix.trace_smul]

lemma finrank_su [Nonempty ι] :
    Module.finrank ℝ (specialUnitaryTangent ι) = Fintype.card ι * Fintype.card ι - 1 := by
  set t := (trIm ι).comp (skewS ι).subtype with ht
  have h1 := LinearMap.finrank_range_add_finrank_ker t
  rw [finrank_skew] at h1
  have hsurj : LinearMap.range t = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by
      have := Fintype.card_pos (α := ι); positivity
    refine ⟨⟨(((r / Fintype.card ι : ℝ) : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ), ?_⟩, ?_⟩
    · show star _ = -_
      simp [star_smul, Matrix.star_eq_conjTranspose]
    · simp [ht, trIm, Matrix.trace_smul, Matrix.trace_one]
  rw [hsurj, finrank_top, Module.finrank_self] at h1
  have hk : LinearMap.ker t = (specialUnitaryTangent ι).comap (skewS ι).subtype := by
    ext ⟨A, hA⟩
    have hA' : star A = -A := hA
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    show (Matrix.trace A).im = 0 ↔ star A = -A ∧ Matrix.trace A = 0
    have hre : (Matrix.trace A).re = 0 := by
      have h := congrArg Matrix.trace hA'
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Matrix.trace_neg] at h
      have := congrArg Complex.re h
      simp at this
      linarith
    constructor
    · intro him; exact ⟨hA', Complex.ext hre him⟩
    · intro h; rw [h.2]; simp
  have hle : specialUnitaryTangent ι ≤ skewS ι := fun A hA => hA.1
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [hk, h2] at h1
  omega
end

section
variable (a b : ℕ)

noncomputable def kL : Matrix (Fin a) (Fin a) ℂ →ₗ[ℝ] Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ where
  toFun A := Matrix.kronecker A (1 : Matrix (Fin b) (Fin b) ℂ)
  map_add' A B := by ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, add_mul]
  map_smul' r A := by ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]

noncomputable def kR : Matrix (Fin b) (Fin b) ℂ →ₗ[ℝ] Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ where
  toFun B := Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) B
  map_add' A B := by ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, mul_add]
  map_smul' r A := by ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, mul_left_comm]

lemma kL_inj (hb : 0 < b) : Function.Injective (kL a b) := by
  intro A B h
  ext i j
  have := congrFun (congrFun h (i, ⟨0, hb⟩)) (j, ⟨0, hb⟩)
  simpa [kL, Matrix.kroneckerMap_apply] using this

lemma kR_inj (ha : 0 < a) : Function.Injective (kR a b) := by
  intro A B h
  ext i j
  have := congrFun (congrFun h (⟨0, ha⟩, i)) (⟨0, ha⟩, j)
  simpa [kR, Matrix.kroneckerMap_apply] using this

lemma left_eq : tensorLeftTangent a b = (specialUnitaryTangent (Fin a)).map (kL a b) := by
  unfold tensorLeftTangent
  show Submodule.span ℝ (kL a b '' ((specialUnitaryTangent (Fin a) : Submodule ℝ _) : Set _)) = _
  rw [Submodule.span_image, Submodule.span_eq]

lemma right_eq : tensorRightTangent a b = (specialUnitaryTangent (Fin b)).map (kR a b) := by
  unfold tensorRightTangent
  show Submodule.span ℝ (kR a b '' ((specialUnitaryTangent (Fin b) : Submodule ℝ _) : Set _)) = _
  rw [Submodule.span_image, Submodule.span_eq]
end

section
variable (a b : ℕ)

lemma left_le : tensorLeftTangent a b ≤ specialUnitaryTangent (Fin a × Fin b) := by
  rw [left_eq]
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨?_, ?_⟩
  · show star (Matrix.kronecker A (1 : Matrix (Fin b) (Fin b) ℂ)) = - Matrix.kronecker A 1
    have h : star A = -A := hA.1
    ext ⟨i, k⟩ ⟨j, l⟩
    have h3 := congrFun (congrFun h i) j
    simp only [Matrix.star_apply, Matrix.neg_apply] at h3 ⊢
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.neg_apply]
    by_cases hkl : k = l
    · subst hkl; simp [Matrix.star_apply] at h3 ⊢; rw [h3]
    · simp [hkl, Ne.symm hkl]
  · show Matrix.trace (Matrix.kronecker A (1 : Matrix (Fin b) (Fin b) ℂ)) = 0
    have := hA.2
    simp only [Matrix.trace, Matrix.diag, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] at this ⊢
    simp
    rw [← Finset.mul_sum, this, mul_zero]

lemma right_le : tensorRightTangent a b ≤ specialUnitaryTangent (Fin a × Fin b) := by
  rw [right_eq]
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨?_, ?_⟩
  · show star (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) A) = - Matrix.kronecker 1 A
    have h : star A = -A := hA.1
    ext ⟨i, k⟩ ⟨j, l⟩
    have h3 := congrFun (congrFun h k) l
    simp only [Matrix.star_apply, Matrix.neg_apply] at h3 ⊢
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.neg_apply]
    by_cases hij : i = j
    · subst hij; simp [Matrix.star_apply] at h3 ⊢; rw [h3]
    · simp [hij, Ne.symm hij]
  · show Matrix.trace (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) A) = 0
    have := hA.2
    simp only [Matrix.trace, Matrix.diag, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] at this ⊢
    simp
    first | (rw [← Finset.mul_sum, this, mul_zero]) | (rw [← Finset.sum_mul, this, zero_mul]) | (right; exact this)

lemma inf_bot (ha : 0 < a) (hb : 0 < b) : tensorLeftTangent a b ⊓ tensorRightTangent a b = ⊥ := by
  rw [left_eq, right_eq]
  rw [eq_bot_iff]
  rintro _ ⟨⟨A, hA, rfl⟩, ⟨B, hB, hBA⟩⟩
  have hBA' : Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) B = Matrix.kronecker A (1 : Matrix (Fin b) (Fin b) ℂ) := hBA
  have e : ∀ i j k l, (if i = j then (1:ℂ) else 0) * B k l = A i j * (if k = l then 1 else 0) := by
    intro i j k l
    have := congrFun (congrFun hBA' (i, k)) (j, l)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using this
  have hdiag : ∀ i k, A i i = B k k := by
    intro i k
    have := e i i k k; simpa using this.symm
  have hA0 : A = Matrix.diagonal (fun _ => A ⟨0, ha⟩ ⟨0, ha⟩) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hdiag i ⟨0, hb⟩, hdiag ⟨0, ha⟩ ⟨0, hb⟩]
    · have := e i j ⟨0, hb⟩ ⟨0, hb⟩
      simp [hij] at this
      simp [Matrix.diagonal_apply_ne _ hij, this.symm]
  have htr := hA.2
  rw [hA0] at htr
  simp [Matrix.trace_diagonal] at htr
  have : A = 0 := by
    rw [hA0]
    have h0 : A ⟨0, ha⟩ ⟨0, ha⟩ = 0 := by
      rcases htr with h | h
      · omega
      · exact h
    simp [h0]
  subst this
  simp
end

lemma finrank_left (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Module.finrank ℝ (tensorLeftTangent a b) = a * a - 1 := by
  haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  rw [left_eq]
  rw [← (Submodule.equivMapOfInjective _ (kL_inj a b hb) _).finrank_eq]
  rw [finrank_su]; simp

lemma finrank_right (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Module.finrank ℝ (tensorRightTangent a b) = b * b - 1 := by
  haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  rw [right_eq]
  rw [← (Submodule.equivMapOfInjective _ (kR_inj a b ha) _).finrank_eq]
  rw [finrank_su]; simp

lemma finrank_comap (a b : ℕ) (p : Submodule ℝ (Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ))
    (hp : p ≤ specialUnitaryTangent (Fin a × Fin b)) :
    Module.finrank ℝ (p.comap (specialUnitaryTangent (Fin a × Fin b)).subtype) = Module.finrank ℝ p :=
  (Submodule.comapSubtypeEquivOfLe hp).finrank_eq

lemma dims (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Module.finrank ℝ (specialUnitaryTangent (Fin a × Fin b)) = a * b * (a * b) - 1 ∧
    Module.finrank ℝ (OneFactorQuotient a b) = a * a * (b * b - 1) ∧
    Module.finrank ℝ (TwoFactorQuotient a b) = (a * a - 1) * (b * b - 1) := by
  haveI : Nonempty (Fin a × Fin b) := ⟨(⟨0, ha⟩, ⟨0, hb⟩)⟩
  have hsu : Module.finrank ℝ (specialUnitaryTangent (Fin a × Fin b)) = a * b * (a * b) - 1 := by
    rw [finrank_su]; simp
  have hA : 0 < a * a := Nat.mul_pos ha ha
  have hB : 0 < b * b := Nat.mul_pos hb hb
  refine ⟨hsu, ?_, ?_⟩
  · have h := Submodule.finrank_quotient_add_finrank
      ((tensorLeftTangent a b).comap (specialUnitaryTangent (Fin a × Fin b)).subtype)
    rw [finrank_comap a b _ (left_le a b), finrank_left a b ha hb, hsu] at h
    show Module.finrank ℝ (_ ⧸ _) = _
    have e : a * b * (a * b) = (a * a) * (b * b) := by ring
    rw [e] at h
    have : a * a * (b * b - 1) = a * a * (b * b) - a * a := by
      rw [Nat.mul_sub, mul_one]
    rw [this]
    have : a * a * (b * b) ≥ a * a := Nat.le_mul_of_pos_right _ hB
    omega
  · have h := Submodule.finrank_quotient_add_finrank
      ((tensorLeftTangent a b ⊔ tensorRightTangent a b).comap (specialUnitaryTangent (Fin a × Fin b)).subtype)
    have hle : tensorLeftTangent a b ⊔ tensorRightTangent a b ≤ specialUnitaryTangent (Fin a × Fin b) :=
      sup_le (left_le a b) (right_le a b)
    rw [finrank_comap a b _ hle] at h
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (tensorLeftTangent a b) (tensorRightTangent a b)
    rw [inf_bot a b ha hb, finrank_bot, finrank_left a b ha hb, finrank_right a b ha hb] at hs
    rw [hsu] at h
    show Module.finrank ℝ (_ ⧸ _) = _
    have e : a * b * (a * b) = (a * a) * (b * b) := by ring
    rw [e] at h
    generalize a * a = X at *
    generalize b * b = Y at *
    obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, Y = y + 1 := ⟨Y - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    have e2 : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
    rw [e2] at h
    omega

theorem solution (m mu : ℕ) (hmu : mu ≤ m) :
    Module.finrank ℝ (specialUnitaryTangent (Fin (2 ^ m))) = 4 ^ m - 1 ∧
    Module.finrank ℝ (OneFactorQuotient (2 ^ (m - mu)) (2 ^ mu)) =
      4 ^ (m - mu) * (4 ^ mu - 1) ∧
    Module.finrank ℝ (TwoFactorQuotient (2 ^ (m - mu)) (2 ^ mu)) =
      (4 ^ (m - mu) - 1) * (4 ^ mu - 1) := by
  have hp : ∀ k : ℕ, 2 ^ k * 2 ^ k = 4 ^ k := fun k => by
    rw [← mul_pow]; norm_num
  haveI : Nonempty (Fin (2 ^ m)) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨h1, h2, h3⟩ := dims (2 ^ (m - mu)) (2 ^ mu) (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_su]; simp [hp]
  · rw [h2, hp, hp]
  · rw [h3, hp, hp]
