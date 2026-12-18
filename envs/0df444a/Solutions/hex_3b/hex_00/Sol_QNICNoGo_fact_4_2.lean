-- Prove2me | solution 1 for QNICNoGo.fact_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:51:58.335466+00:00
-- url     : https://prove2.me/submissions/6d7dc223-c0d8-457c-82c3-d4b9160e4bc4

import Definitions.hex_99.hex_19.Def_QNICNoGo_Supermap

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix ComplexOrder

open QNICNoGo

namespace QNICAux39G

open Matrix

section simps
variable {a b e : Type}

@[simp] lemma entryL_apply' (i : a) (j : b) (X : Matrix a b ℂ) : entryL i j X = X i j := rfl

@[simp] lemma matOfLin_apply' {V : Type} [AddCommMonoid V] [Module ℂ V] {b' c' : Type}
    (L : b' → c' → (V →ₗ[ℂ] ℂ)) (v : V) (i : b') (j : c') : matOfLin L v i j = L i j v := rfl

@[simp] lemma prependL_apply' (τ : Matrix e e ℂ) (X : Matrix a a ℂ) (i j : e × a) :
    prependL τ X i j = τ i.1 j.1 * X i.2 j.2 := rfl

@[simp] lemma appendR_apply' (τ : Matrix e e ℂ) (X : Matrix a a ℂ) (i j : a × e) :
    appendR τ X i j = τ i.2 j.2 * X i.1 j.1 := rfl

@[simp] lemma blkR_apply' (e₁ e₂ : e) (X : Matrix (a × e) (a × e) ℂ) (x y : a) :
    blkR e₁ e₂ X x y = X (x, e₁) (y, e₂) := rfl

@[simp] lemma blkL_apply' (e₁ e₂ : e) (X : Matrix (e × a) (e × a) ℂ) (x y : a) :
    blkL e₁ e₂ X x y = X (e₁, x) (e₂, y) := rfl

@[simp] lemma rei_apply' (σ : a ≃ b) (X : Matrix a a ℂ) (i j : b) :
    rei σ X i j = X (σ.symm i) (σ.symm j) := rfl

@[simp] lemma ptr1_apply' [Fintype e] (X : Matrix (e × a) (e × a) ℂ) (i j : a) :
    ptr1 X i j = ∑ k : e, X (k, i) (k, j) := by
  simp [ptr1, LinearMap.sum_apply]

@[simp] lemma ptr2_apply' [Fintype e] (X : Matrix (a × e) (a × e) ℂ) (i j : a) :
    ptr2 X i j = ∑ k : e, X (i, k) (j, k) := by
  simp [ptr2, LinearMap.sum_apply]

@[simp] lemma mulLeftL_apply' [Fintype a] (P X : Matrix a a ℂ) : mulLeftL P X = P * X := rfl

@[simp] lemma ampR_apply' {c : Type} (N : LMap a c) (X : Matrix (a × e) (a × e) ℂ) (i j : c × e) :
    ampR N e X i j = N (blkR i.2 j.2 X) i.1 j.1 := rfl

@[simp] lemma ampL_apply' {c : Type} (N : LMap a c) (X : Matrix (e × a) (e × a) ℂ) (i j : e × c) :
    ampL e N X i j = N (blkL i.1 j.1 X) i.2 j.2 := rfl

@[simp] lemma phiPlus_apply' [Fintype a] [DecidableEq a] (i j : a × a) :
    phiPlus a i j = if i.1 = i.2 ∧ j.1 = j.2 then ((Fintype.card a : ℂ))⁻¹ else 0 := rfl

end simps

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

/-! ### Complete positivity toolkit -/

lemma blkR_ampR {α β e : Type} (M : LMap α β) (Z : Matrix (α × e) (α × e) ℂ) (e₁ e₂ : e) :
    blkR e₁ e₂ (ampR M e Z) = M (blkR e₁ e₂ Z) := by
  ext x y; rfl

lemma ampR_comp {α β γ e : Type} (N : LMap β γ) (M : LMap α β) :
    ampR (N ∘ₗ M) e = ampR N e ∘ₗ ampR M e := by
  apply LinearMap.ext; intro Z; ext i j
  simp only [ampR_apply', LinearMap.comp_apply, blkR_ampR]

lemma isCP_comp {α β γ : Type} {N : LMap β γ} {M : LMap α β} (hN : IsCP N) (hM : IsCP M) :
    IsCP (N ∘ₗ M) := by
  intro e _ _ Z hZ
  rw [ampR_comp, LinearMap.comp_apply]
  exact hN e _ (hM e Z hZ)

lemma isCP_rei {α β : Type} (σ : α ≃ β) : IsCP (rei σ) := by
  intro e _ _ Z hZ
  have h : ampR (rei σ) e Z = Z.submatrix (fun p : β × e => (σ.symm p.1, p.2))
      (fun p : β × e => (σ.symm p.1, p.2)) := by
    ext i j; rfl
  rw [h]
  exact hZ.submatrix _

lemma isCP_prependL {α e' : Type} [Fintype α] [Fintype e'] [DecidableEq e'] (τ : Matrix e' e' ℂ)
    (hτ : τ.PosSemidef) : IsCP (prependL (a := α) τ) := by
  intro e _ _ Z hZ
  have h : ampR (prependL (a := α) τ) e Z = (Matrix.kronecker τ Z).submatrix
      (fun p : (e' × α) × e => (p.1.1, (p.1.2, p.2)))
      (fun p : (e' × α) × e => (p.1.1, (p.1.2, p.2))) := by
    ext i j; rfl
  rw [h]
  exact (hτ.kronecker hZ).submatrix _

lemma kron_one_eq {α β e : Type} [DecidableEq e] (V : Matrix β α ℂ) :
    Matrix.kronecker V (1 : Matrix e e ℂ) =
      Matrix.of fun (p : β × e) (q : α × e) => V p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp [Matrix.kronecker_apply, Matrix.one_apply]

lemma ampR_conjL {α β e : Type} [Fintype α] [Fintype β] [Fintype e] [DecidableEq e]
    (V : Matrix β α ℂ) (Z : Matrix (α × e) (α × e) ℂ) :
    ampR (conjL V) e Z = Matrix.kronecker V (1 : Matrix e e ℂ) * Z *
      (Matrix.kronecker V (1 : Matrix e e ℂ))ᴴ := by
  rw [kron_one_eq]
  ext ⟨i, f₁⟩ ⟨j, f₂⟩
  simp only [ampR_apply', conjL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    blkR_apply', Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp [Finset.sum_mul, mul_ite, ite_mul, Finset.sum_ite_eq]
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

lemma isCP_conjL {α β : Type} [Fintype α] [Fintype β] (V : Matrix β α ℂ) : IsCP (conjL V) := by
  intro e _ _ Z hZ
  rw [ampR_conjL]
  exact hZ.mul_mul_conjTranspose_same _


lemma re_trace_mul_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h1 : (star C * C * B).trace = (C * B * Cᴴ).trace := by
    rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hB.mul_mul_conjTranspose_same C).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

/-! ### Choi matrices -/

/-- The unnormalized maximally entangled projector `ΩΩ*` on `α ⊗ α`. -/
def omegaM (α : Type) [Fintype α] [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

lemma omegaM_psd {α : Type} [Fintype α] [DecidableEq α] : (omegaM α).PosSemidef := by
  have h : omegaM α = vecMulVec (fun k : α × α => if k.1 = k.2 then (1 : ℂ) else 0)
      (star (fun k : α × α => if k.1 = k.2 then (1 : ℂ) else 0)) := by
    ext i j
    simp only [omegaM, Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [hi, hj]
  rw [h]
  exact posSemidef_vecMulVec_self_star _

lemma blkR_omegaM {α : Type} [Fintype α] [DecidableEq α] (r₁ r₂ : α) :
    blkR r₁ r₂ (omegaM α) = Matrix.single r₁ r₂ 1 := by
  ext p q
  simp only [blkR_apply', omegaM, Matrix.of_apply, Matrix.single_apply]
  by_cases h1 : r₁ = p <;> by_cases h2 : r₂ = q <;> simp [h1, h2, eq_comm]

/-- The Choi matrix `J(N) = (N ⊗ 1)(ΩΩ*)`. -/
noncomputable def choi {α β : Type} [Fintype α] [DecidableEq α] (N : LMap α β) :
    Matrix (β × α) (β × α) ℂ :=
  ampR N α (omegaM α)

lemma choi_apply {α β : Type} [Fintype α] [DecidableEq α] (N : LMap α β) (o₁ o₂ : β)
    (r₁ r₂ : α) : choi N (o₁, r₁) (o₂, r₂) = N (Matrix.single r₁ r₂ 1) o₁ o₂ := by
  simp only [choi, ampR_apply', blkR_omegaM]

lemma choi_psd {α β : Type} [Fintype α] [DecidableEq α] {N : LMap α β} (hN : IsCP N) :
    (choi N).PosSemidef :=
  hN α _ omegaM_psd

lemma choi_sub {α β : Type} [Fintype α] [DecidableEq α] (N M : LMap α β) :
    choi (N - M) = choi N - choi M := by
  ext i j
  simp only [choi, ampR_apply', LinearMap.sub_apply, Matrix.sub_apply]

/-- A positive semidefinite matrix with a zero diagonal entry has a zero row. -/
lemma psd_row_zero {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {i : ι} (hi : M i i = 0) (j : ι) : M j i = 0 := by
  have h0 : star (Pi.single i (1 : ℂ)) ⬝ᵥ M *ᵥ (Pi.single i 1) = 0 := by
    rw [Matrix.mulVec_single_one]
    simp [hi]
  have := (hM.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp h0
  have := congrFun this j
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at this
  exact this

lemma psd_col_zero {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {i : ι} (hi : M i i = 0) (j : ι) : M i j = 0 := by
  have h := psd_row_zero hM hi j
  have hH := hM.isHermitian
  have : M i j = star (M j i) := by
    rw [← conjTranspose_apply, hH.eq]
  rw [this, h, star_zero]

lemma ext_single {α β : Type} [Fintype α] [DecidableEq α] {N M : LMap α β}
    (h : ∀ i j, N (Matrix.single i j 1) = M (Matrix.single i j 1)) : N = M := by
  apply LinearMap.ext
  intro ρ
  rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Matrix.single i j (ρ i j) = ρ i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, h]

lemma blkL_eq_conjL {α c' : Type} [Fintype α] [DecidableEq α] [Fintype c'] [DecidableEq c']
    (x0 : α) : (blkL x0 x0 : LMap (α × c') c') =
      conjL (Matrix.of fun (y : c') (p : α × c') => if p = (x0, y) then (1 : ℂ) else 0) := by
  apply LinearMap.ext; intro X; ext y y'
  simp only [blkL_apply', conjL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  simp [Finset.sum_ite_eq', ite_mul, mul_ite]

lemma ketbra_psd {α : Type} [Fintype α] [DecidableEq α] (x0 : α) : (ketbra x0 x0).PosSemidef := by
  have : ketbra x0 x0 = diagonal (Pi.single x0 (1 : ℂ)) := by
    ext i j
    simp only [ketbra, Matrix.single_apply, diagonal_apply, Pi.single_apply]
    by_cases h1 : x0 = i <;> by_cases h2 : i = j <;> simp_all [eq_comm]
  rw [this, posSemidef_diagonal_iff]
  intro i
  by_cases h : i = x0
  · subst h; simp
  · simp [h]

lemma blkL_single {α β : Type} [DecidableEq α] [DecidableEq β] (x₁ x₂ a₁ a₂ : α) (b₁ b₂ : β) :
    blkL x₁ x₂ (Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ)) =
      if x₁ = a₁ ∧ x₂ = a₂ then Matrix.single b₁ b₂ 1 else 0 := by
  by_cases h : x₁ = a₁ ∧ x₂ = a₂
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    ext y y'
    simp only [blkL_apply', Matrix.single_apply, Prod.mk.injEq, true_and]
  · rw [if_neg h]
    ext y y'
    simp only [blkL_apply', Matrix.single_apply, Prod.mk.injEq, Matrix.zero_apply]
    rw [if_neg]
    rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
    exact h ⟨h1.symm, h2.symm⟩

end QNICAux39G

open QNICAux39G

theorem solution {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] :
    DownClosed (idTensorCPSet a b c) := by
  rintro X ⟨B, hB, rfl⟩ Z hZ hZX
  rcases isEmpty_or_nonempty a with ha | ⟨⟨x0⟩⟩
  · refine ⟨0, fun e _ _ Y _ => ?_, ?_⟩
    · have : ampR (0 : LMap b c) e Y = 0 := by ext i j; simp
      rw [this]; exact Matrix.PosSemidef.zero
    · apply LinearMap.ext; intro ρ; ext i j
      exact (IsEmpty.false i.1).elim
  · set M := choi Z with hMdef
    have hM : M.PosSemidef := choi_psd hZ
    have hN : (choi (ampL a B) - M).PosSemidef := by
      rw [hMdef, ← choi_sub]; exact choi_psd hZX
    have hJX : ∀ (x₁ : a) (c₁ : c) (a₁ : a) (b₁ : b) (x₂ : a) (c₂ : c) (a₂ : a) (b₂ : b),
        choi (ampL a B) ((x₁, c₁), (a₁, b₁)) ((x₂, c₂), (a₂, b₂)) =
          if x₁ = a₁ ∧ x₂ = a₂ then B (Matrix.single b₁ b₂ 1) c₁ c₂ else 0 := by
      intro x₁ c₁ a₁ b₁ x₂ c₂ a₂ b₂
      rw [choi_apply, ampL_apply', blkL_single]
      split_ifs <;> simp
    -- Part (i): vanishing off the diagonal of the `A` pair
    have hdiag0 : ∀ (x₁ : a) (c₁ : c) (a₁ : a) (b₁ : b), x₁ ≠ a₁ →
        M ((x₁, c₁), (a₁, b₁)) ((x₁, c₁), (a₁, b₁)) = 0 := by
      intro x₁ c₁ a₁ b₁ hne
      have h1 := hM.diag_nonneg (i := ((x₁, c₁), (a₁, b₁)))
      have h2 := hN.diag_nonneg (i := ((x₁, c₁), (a₁, b₁)))
      rw [Matrix.sub_apply, hJX, if_neg (by tauto), zero_sub, neg_nonneg] at h2
      exact le_antisymm h2 h1
    -- Part (ii): independence of the diagonal value
    have hindep : ∀ (j : (a × c) × (a × b)) (x x' : a) (c₁ : c) (b₁ : b),
        M j ((x, c₁), (x, b₁)) = M j ((x', c₁), (x', b₁)) := by
      intro j x x' c₁ b₁
      set v : (a × c) × (a × b) → ℂ :=
        Pi.single ((x, c₁), (x, b₁)) 1 - Pi.single ((x', c₁), (x', b₁)) 1 with hv
      have hJXv : choi (ampL a B) *ᵥ v = 0 := by
        funext ⟨⟨o₁, o₂⟩, ⟨r₁, r₂⟩⟩
        simp only [hv, Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply,
          Pi.zero_apply, Matrix.col_apply, hJX]
        simp
      have hsum : star v ⬝ᵥ (M *ᵥ v) + star v ⬝ᵥ ((choi (ampL a B) - M) *ᵥ v) = 0 := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, hJXv, dotProduct_zero]
      have h1 := hM.dotProduct_mulVec_nonneg v
      have h2 := hN.dotProduct_mulVec_nonneg v
      have h3 : star v ⬝ᵥ (M *ᵥ v) = 0 := by
        have h4 : star v ⬝ᵥ (M *ᵥ v) = -(star v ⬝ᵥ ((choi (ampL a B) - M) *ᵥ v)) :=
          eq_neg_of_add_eq_zero_left hsum
        apply le_antisymm _ h1
        rw [h4, neg_nonpos]; exact h2
      have hMv := (hM.dotProduct_mulVec_zero_iff v).mp h3
      have := congrFun hMv j
      simp only [hv, Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply,
        Pi.zero_apply, Matrix.col_apply] at this
      exact sub_eq_zero.mp this
    have hindep' : ∀ (j : (a × c) × (a × b)) (x x' : a) (c₁ : c) (b₁ : b),
        M ((x, c₁), (x, b₁)) j = M ((x', c₁), (x', b₁)) j := by
      intro j x x' c₁ b₁
      have hH := hM.isHermitian
      have e1 : M ((x, c₁), (x, b₁)) j = star (M j ((x, c₁), (x, b₁))) := by
        rw [← Matrix.conjTranspose_apply, hH.eq]
      have e2 : M ((x', c₁), (x', b₁)) j = star (M j ((x', c₁), (x', b₁))) := by
        rw [← Matrix.conjTranspose_apply, hH.eq]
      rw [e1, e2, hindep]
    -- the reduced map
    set B' : LMap b c := blkL x0 x0 ∘ₗ Z ∘ₗ prependL (ketbra x0 x0) with hB'
    refine ⟨B', ?_, ?_⟩
    · rw [hB', blkL_eq_conjL]
      exact isCP_comp (isCP_conjL _) (isCP_comp hZ (isCP_prependL _ (ketbra_psd x0)))
    · apply ext_single
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      have hZM : ∀ (o₁ o₂ : a × c) (r₁ r₂ : a × b),
          Z (Matrix.single r₁ r₂ 1) o₁ o₂ = M (o₁, r₁) (o₂, r₂) := fun o₁ o₂ r₁ r₂ =>
        (choi_apply Z o₁ o₂ r₁ r₂).symm
      rw [hZM, ampL_apply', blkL_single]
      by_cases h1 : x₁ = a₁
      · by_cases h2 : x₂ = a₂
        · subst h1; subst h2
          rw [if_pos ⟨rfl, rfl⟩, hindep, hindep' _ x₁ x0]
          -- `B'(|b₁⟩⟨b₂|) c₁ c₂ = M ((x0,c₁),(x0,b₁)) ((x0,c₂),(x0,b₂))`
          rw [hB', LinearMap.comp_apply, LinearMap.comp_apply, blkL_apply']
          have hpre : prependL (ketbra x0 x0) (Matrix.single b₁ b₂ (1 : ℂ)) =
              Matrix.single (x0, b₁) (x0, b₂) 1 := by
            ext ⟨p1, p2⟩ ⟨q1, q2⟩
            simp only [prependL_apply', ketbra, Matrix.single_apply, Prod.mk.injEq]
            rw [ite_zero_mul_ite_zero, mul_one]
            apply if_congr _ rfl rfl
            tauto
          rw [hpre, hZM]
        · rw [if_neg (by tauto), map_zero, Matrix.zero_apply]
          exact psd_row_zero hM (hdiag0 x₂ c₂ a₂ b₂ h2) _
      · rw [if_neg (by tauto), map_zero, Matrix.zero_apply]
        exact psd_col_zero hM (hdiag0 x₁ c₁ a₁ b₁ h1) _
