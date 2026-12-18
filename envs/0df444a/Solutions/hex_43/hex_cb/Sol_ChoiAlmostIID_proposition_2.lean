-- Prove2me | solution 1 for ChoiAlmostIID.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:59:00.946289+00:00
-- url     : https://prove2.me/submissions/2075ad58-e3ac-4f57-9f25-5823a605cf22

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal Kronecker

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ExB

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

lemma piTensor_mul' {n : ℕ} (M : Fin n → Matrix c b ℂ) (M' : Fin n → Matrix b a ℂ) :
    piTensor M * piTensor M' = piTensor (fun i => M i * M' i) := by
  ext y x
  simp only [Matrix.mul_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma piTensor_conjTranspose' {n : ℕ} (M : Fin n → Matrix c a ℂ) :
    (piTensor M)ᴴ = piTensor (fun i => (M i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, piTensor, Matrix.of_apply]
  rw [star_prod]

lemma piTensor_sum' {n : ℕ} {ι : Type} [Fintype ι] (G : Fin n → ι → Matrix c a ℂ) :
    ∑ L : Fin n → ι, piTensor (fun i => G i (L i)) = piTensor (fun i => ∑ l, G i l) := by
  ext y x
  simp only [Matrix.sum_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma piTensor_one' {n : ℕ} :
    piTensor (fun _ : Fin n => (1 : Matrix a a ℂ)) = 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma piTensor_single' {n : ℕ} (u v : Fin n → a) :
    piTensor (fun i => (Matrix.single (u i) (v i) (1 : ℂ) : Matrix a a ℂ)) =
      Matrix.single u v 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.single_apply]
  by_cases h : u = y ∧ v = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ∃ i, ¬ (u i = y i ∧ v i = x i) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma tensorPowMap_single' (f : SupOp a b) (n : ℕ) (u v : Fin n → a) :
    tensorPowMap f n (Matrix.single u v 1) =
      piTensor (fun i => f (Matrix.single (u i) (v i) 1)) := by
  unfold tensorPowMap
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single v (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
  simp

lemma mul_single_mul_apply' {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (K : Matrix β α ℂ) (u v : α) (y y' : β) :
    (K * Matrix.single u v (1 : ℂ) * Kᴴ) y y' = K y u * star (K y' v) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

/-- Expansion of a conjugation in matrix units. -/
lemma conj_eq_sum_single {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (P : Matrix β α ℂ) (X : Matrix α α ℂ) :
    P * X * Pᴴ = ∑ x, ∑ x', X x x' • (P * Matrix.single x x' (1 : ℂ) * Pᴴ) := by
  have hXe : X = ∑ x, ∑ x', X x x' • Matrix.single x x' (1 : ℂ) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [show P * X * Pᴴ = P * (∑ x, ∑ x', X x x' • Matrix.single x x' (1 : ℂ)) * Pᴴ from
    congrArg (fun Y => P * Y * Pᴴ) hXe]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- A Kraus representation of a map. -/
def IsKraus {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι] (f : SupOp α β)
    (K : ι → Matrix β α ℂ) : Prop :=
  (∀ X, f X = ∑ i, K i * X * (K i)ᴴ) ∧ ∑ i, (K i)ᴴ * K i = 1

lemma isCPTP_of_isKraus {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (h : IsKraus f K) : IsCPTP f :=
  ⟨{ ι := ι, K := K, complete := h.2 }, fun X => h.1 X⟩

lemma isKraus_of_isCPTP {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {f : SupOp α β}
    (h : IsCPTP f) : ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix β α ℂ), IsKraus f K := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N.ι, inferInstance, N.K, fun X => hN X, N.complete⟩

/-- Tensor powers of Kraus maps. -/
lemma isKraus_tensorPowMap {ι : Type} [Fintype ι] {f : SupOp a b} {K : ι → Matrix b a ℂ}
    (h : IsKraus f K) (n : ℕ) :
    IsKraus (tensorPowMap f n) (fun L : Fin n → ι => piTensor (fun i => K (L i))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro X
    have key : ∀ x x' : Fin n → a, piTensor (fun i => f (Matrix.single (x i) (x' i) 1)) =
        ∑ L : Fin n → ι, piTensor (fun i => K (L i)) * Matrix.single x x' (1 : ℂ) *
          (piTensor (fun i => K (L i)))ᴴ := by
      intro x x'
      simp only [h.1]
      rw [← piTensor_sum' (fun i l => K l * Matrix.single (x i) (x' i) 1 * (K l)ᴴ)]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [piTensor_conjTranspose', ← piTensor_single', piTensor_mul', piTensor_mul']
    unfold tensorPowMap
    simp only [key, Finset.smul_sum]
    simp only [conj_eq_sum_single _ X]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_comm
  · simp only [piTensor_conjTranspose', piTensor_mul']
    rw [piTensor_sum' (fun _ l => (K l)ᴴ * K l), h.2, piTensor_one']

lemma kron_sum_sum {α β γ δ ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Matrix α β ℂ)
    (B : κ → Matrix γ δ ℂ) :
    (∑ i, A i) ⊗ₖ (∑ j, B j) = ∑ p : ι × κ, A p.1 ⊗ₖ B p.2 := by
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- Tensor products of Kraus maps. -/
lemma isKraus_tensorMap {a₁ a₂ b₁ b₂ ι κ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype a₂]
    [DecidableEq a₂] [Fintype b₁] [DecidableEq b₁] [Fintype b₂] [DecidableEq b₂] [Fintype ι]
    [Fintype κ] {f : SupOp a₁ b₁} {g : SupOp a₂ b₂} {K : ι → Matrix b₁ a₁ ℂ}
    {M : κ → Matrix b₂ a₂ ℂ} (hf : IsKraus f K) (hg : IsKraus g M) :
    IsKraus (tensorMap f g) (fun p : ι × κ => K p.1 ⊗ₖ M p.2) := by
  classical
  refine ⟨?_, ?_⟩
  · intro X
    have key : ∀ x x' : a₁ × a₂, (f (Matrix.single x.1 x'.1 1)) ⊗ₖ (g (Matrix.single x.2 x'.2 1)) =
        ∑ p : ι × κ, (K p.1 ⊗ₖ M p.2) * Matrix.single x x' (1 : ℂ) * (K p.1 ⊗ₖ M p.2)ᴴ := by
      intro x x'
      rw [hf.1, hg.1, kron_sum_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
        Matrix.single_kronecker_single, mul_one]
    unfold tensorMap
    simp only [key, Finset.smul_sum]
    simp only [conj_eq_sum_single _ X]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_comm
  · simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [← kron_sum_sum (fun i => (K i)ᴴ * K i) (fun j => (M j)ᴴ * M j), hf.2, hg.2,
      Matrix.one_kronecker_one]

lemma submatrix_sum' {α β γ δ ι : Type} [Fintype ι] (A : ι → Matrix α β ℂ) (r : γ → α)
    (c : δ → β) : (∑ k, A k).submatrix r c = ∑ k, (A k).submatrix r c := by
  ext; simp [Matrix.sum_apply]

/-- Lifting a Kraus map along the site splitting. -/
lemma isKraus_liftSplit {n p q : ℕ} (h : n = p + q) {ι : Type} [Fintype ι]
    {F : SupOp ((Fin p → a) × (Fin q → a)) ((Fin p → b) × (Fin q → b))}
    {Q : ι → Matrix ((Fin p → b) × (Fin q → b)) ((Fin p → a) × (Fin q → a)) ℂ}
    (hF : IsKraus F Q) :
    IsKraus (liftSplit h F) (fun k => (Q k).submatrix (splitAt h b) (splitAt h a)) := by
  refine ⟨?_, ?_⟩
  · intro X
    unfold liftSplit
    rw [hF.1]
    rw [submatrix_sum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_submatrix]
    show (Q k * X.submatrix (splitAt h a).symm (splitAt h a).symm * (Q k)ᴴ).submatrix
        (splitAt h b) (splitAt h b) =
      (Q k).submatrix (splitAt h b) (splitAt h a) * X * (Q k)ᴴ.submatrix (splitAt h a) (splitAt h b)
    have hX : X = (X.submatrix (splitAt h a).symm (splitAt h a).symm).submatrix (splitAt h a)
        (splitAt h a) := by
      rw [Matrix.submatrix_submatrix]; simp
    conv_rhs => rw [hX]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  · simp only [Matrix.conjTranspose_submatrix]
    simp only [Matrix.submatrix_mul_equiv]
    rw [← submatrix_sum', hF.2, Matrix.submatrix_one_equiv]

lemma permMat_apply' {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n → c) :
    permMat (c := c) π x y = if y = x ∘ π then 1 else 0 := rfl

lemma permMat_conjTranspose' {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permMat (c := c) π)ᴴ = permMat π⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMat_apply']
  by_cases h : x = y ∘ π
  · rw [if_pos h, if_pos]
    · simp
    · rw [h]; funext i; simp
  · rw [if_neg h, if_neg]
    · simp
    · intro h'; apply h; rw [h']; funext i; simp

lemma permMat_mul' {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat (c := c) σ * permMat τ = permMat (σ * τ) := by
  ext x y
  simp only [Matrix.mul_apply, permMat_apply', ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rfl

lemma permMat_one' {n : ℕ} : permMat (c := c) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp only [permMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [h']
    rfl

lemma permMat_unitary_left {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permMat (c := c) π)ᴴ * permMat π = 1 := by
  rw [permMat_conjTranspose', permMat_mul', inv_mul_cancel, permMat_one']

lemma permMat_unitary_right {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permMat (c := c) π * (permMat π)ᴴ = 1 := by
  rw [permMat_conjTranspose', permMat_mul', mul_inv_cancel, permMat_one']

/-- The permutation-averaged mixture of a Kraus map is a Kraus map. -/
lemma isKraus_mixture {n : ℕ} {κ : Type} [Fintype κ] {F : SupOp (Fin n → a) (Fin n → b)}
    {Q : κ → Matrix (Fin n → b) (Fin n → a) ℂ} (hF : IsKraus F Q) :
    IsKraus (fun X => ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
        permConj π (F ((permMat π)ᴴ * X * permMat π)))
      (fun p : Equiv.Perm (Fin n) × κ => ((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹ •
        (permMat (c := b) p.1 * Q p.2 * (permMat (c := a) p.1)ᴴ)) := by
  have hs : star (((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹) * ((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹ =
      ((n.factorial : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hs' : ((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹ * star (((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹) =
      ((n.factorial : ℂ))⁻¹ := by rw [mul_comm, hs]
  refine ⟨?_, ?_⟩
  · intro X
    beta_reduce
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [permConj, hF.1, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Finset.smul_sum, Fintype.sum_prod_type]
    have : ∀ π : Equiv.Perm (Fin n), ∑ k, permMat (c := a) π * ((Q k)ᴴ * (permMat (c := b) π)ᴴ) *
        (permMat (c := b) π * Q k * (permMat (c := a) π)ᴴ) = 1 := by
      intro π
      have e : ∀ k, permMat (c := a) π * ((Q k)ᴴ * (permMat (c := b) π)ᴴ) *
          (permMat (c := b) π * Q k * (permMat (c := a) π)ᴴ) =
          permMat (c := a) π * ((Q k)ᴴ * Q k) * (permMat (c := a) π)ᴴ := by
        intro k
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (permMat (c := b) π)ᴴ (permMat (c := b) π), permMat_unitary_left,
          Matrix.one_mul]
      simp only [e]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hF.2, Matrix.mul_one, permMat_unitary_right]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hs', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- PSD matrices factor as `R Rᴴ`. -/
lemma psd_factor {m : Type} [Fintype m] [DecidableEq m] (J : Matrix m m ℂ) (hJ : J.PosSemidef) :
    ∃ R : Matrix m m ℂ, J = R * Rᴴ := by
  set U : Matrix m m ℂ := (hJ.1.eigenvectorUnitary : Matrix m m ℂ) with hU
  have h := hJ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  have hd : (RCLike.ofReal ∘ hJ.1.eigenvalues : m → ℂ) = fun i =>
      ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) * star ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp only [Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg i)]
    rfl
  refine ⟨U * Matrix.diagonal (fun i => ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ)), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  refine h.trans ?_
  rw [hd]
  rfl

/-- Splitting a sum over strings of pairs. -/
lemma sum_pairs {n : ℕ} {α β : Type} [Fintype α] [Fintype β] {N : Type} [AddCommMonoid N]
    (F : (Fin n → α × β) → N) :
    ∑ z, F z = ∑ x : Fin n → α, ∑ y : Fin n → β, F (fun i => (x i, y i)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv
    { toFun := fun z => ((fun i => (z i).1), (fun i => (z i).2))
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun z => rfl
      right_inv := fun p => rfl } _ _ (fun z => rfl))

/-- The partial trace over the environments preserves the trace. -/
lemma trace_trEn {n : ℕ} {e : Type} [Fintype e] [DecidableEq e]
    (X : Matrix (Fin n → c × e) (Fin n → c × e) ℂ) : (trEn X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, trEn, Matrix.of_apply]
  rw [sum_pairs (fun z => X z z)]

/-- Sum over strings reindexed by a site permutation. -/
lemma sum_comp_perm {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {N : Type} [AddCommMonoid N]
    (π : Equiv.Perm (Fin n)) (F : (Fin n → α) → N) : ∑ x, F (x ∘ π) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl α)) _ _ (fun x => by
    congr 1)

lemma permConj_apply'' {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → c) (Fin n → c) ℂ)
    (y y' : Fin n → c) : permConj π X y y' = X (y ∘ π) (y' ∘ π) := by
  simp [permConj, permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_mul, mul_ite,
    Finset.sum_ite_eq']

lemma conj_single_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (x x' : Fin n → a) :
    (permMat (c := a) π)ᴴ * Matrix.single x x' (1 : ℂ) * permMat π =
      Matrix.single (x ∘ π) (x' ∘ π) 1 := by
  ext u u'
  rw [Matrix.mul_apply, Finset.sum_eq_single x']
  · rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [Matrix.conjTranspose_apply, permMat_apply', Matrix.single_apply, and_self,
        if_true, mul_one]
      by_cases h1 : u = x ∘ ⇑π <;> by_cases h2 : u' = x' ∘ ⇑π <;>
        simp [h1, h2, eq_comm]
    · intro s _ hs
      simp [Matrix.single_apply, Ne.symm hs]
    · simp
  · intro s' _ hs'
    rw [Matrix.mul_apply]
    simp [Matrix.single_apply, Ne.symm hs']
  · simp

lemma single_submatrix_equiv {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (u u' : α) :
    (Matrix.single u u' (1 : ℂ)).submatrix e.symm e.symm = Matrix.single (e u) (e u') 1 := by
  ext v v'
  simp only [Matrix.submatrix_apply, Matrix.single_apply]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, e.apply_symm_apply], by rw [h2, e.apply_symm_apply]⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, e.symm_apply_apply], by rw [← h2, e.symm_apply_apply]⟩

lemma tensorMap_single {a₁ a₂ b₁ b₂ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype a₂]
    [DecidableEq a₂] (f : SupOp a₁ b₁) (g : SupOp a₂ b₂) (p p' : a₁) (q q' : a₂) :
    tensorMap f g (Matrix.single (p, q) (p', q') 1) =
      f (Matrix.single p p' 1) ⊗ₖ g (Matrix.single q q' 1) := by
  unfold tensorMap
  rw [Finset.sum_eq_single (p, q) (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx])
    (by simp)]
  rw [Finset.sum_eq_single (p', q') (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx])
    (by simp)]
  simp

/-- The Choi state of the permutation-averaged mixture. -/
lemma choiSites_mixture {n : ℕ} (F : SupOp (Fin n → a) (Fin n → b)) :
    choiSites (fun X => ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
        permConj π (F ((permMat π)ᴴ * X * permMat π))) =
      ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj π (choiSites F) := by
  ext z w
  simp only [choiSites, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    permConj_apply'', conj_single_perm]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm]
  rfl

/-- The Choi state of `Φ^{⊗m} ⊗ 𝒟` lifted along the site splitting. -/
lemma choiSites_liftSplit {n m r : ℕ} (h : n = m + r) (Φ : SupOp a b)
    (D : SupOp (Fin r → a) (Fin r → b)) :
    choiSites (liftSplit h (tensorMap (tensorPowMap Φ m) D)) =
      Matrix.of fun z w => (∏ i, choi Φ ((splitAt h (b × a) z).1 i) ((splitAt h (b × a) w).1 i)) *
        choiSites D ((splitAt h (b × a) z).2) ((splitAt h (b × a) w).2) := by
  ext z w
  simp only [choiSites, Matrix.of_apply, liftSplit, Matrix.submatrix_apply]
  rw [single_submatrix_equiv]
  rw [show Matrix.single ((splitAt h a) fun i => (z i).2) ((splitAt h a) fun i => (w i).2) (1 : ℂ) =
      Matrix.single (((splitAt h a) fun i => (z i).2).1, ((splitAt h a) fun i => (z i).2).2)
        (((splitAt h a) fun i => (w i).2).1, ((splitAt h a) fun i => (w i).2).2) 1 from rfl,
    tensorMap_single, tensorPowMap_single']
  simp only [Matrix.kroneckerMap_apply, piTensor, Matrix.of_apply, choi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : ((Fintype.card (Fin n → a) : ℂ))⁻¹ =
      ((Fintype.card a : ℂ))⁻¹ ^ m * ((Fintype.card (Fin r → a) : ℂ))⁻¹ := by
    subst h
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [pow_add, mul_inv, inv_pow]
  rw [hc]
  ring_nf
  rfl

lemma trEn_permConj {n : ℕ} {e : Type} [Fintype e] [DecidableEq e] (π : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → c × e) (Fin n → c × e) ℂ) :
    trEn (permConj π X) = permConj π (trEn X) := by
  ext x y
  simp only [trEn, Matrix.of_apply, permConj_apply'']
  exact sum_comp_perm π (fun z => X (fun i => ((x ∘ π) i, z i)) (fun i => ((y ∘ π) i, z i)))

lemma split_pair {n m r : ℕ} (h : n = m + r) {e : Type} (x : Fin n → c) (y : Fin n → e) :
    splitAt h (c × e) (fun i => (x i, y i)) =
      (fun i => ((splitAt h c x).1 i, (splitAt h e y).1 i),
        fun j => ((splitAt h c x).2 j, (splitAt h e y).2 j)) := rfl

/-- Partial trace of the projector onto a split product vector. -/
lemma trEn_ketBra_split {n m r : ℕ} (h : n = m + r) {e : Type} [Fintype e] [DecidableEq e]
    (θ : c × e → ℂ) (ψ : (Fin r → c × e) → ℂ) (T : Matrix c c ℂ)
    (JD : Matrix (Fin r → c) (Fin r → c) ℂ)
    (hθ : ∀ p p', ∑ x, θ (p, x) * star (θ (p', x)) = T p p')
    (hψ : ∀ u v, ∑ x : Fin r → e, ψ (fun i => (u i, x i)) * star (ψ (fun i => (v i, x i))) =
      JD u v) :
    trEn (ketBra (fun z => (∏ i, θ ((splitAt h (c × e) z).1 i)) * ψ (splitAt h (c × e) z).2)
        (fun z => (∏ i, θ ((splitAt h (c × e) z).1 i)) * ψ (splitAt h (c × e) z).2)) =
      Matrix.of fun z w => (∏ i, T ((splitAt h c z).1 i) ((splitAt h c w).1 i)) *
        JD ((splitAt h c z).2) ((splitAt h c w).2) := by
  ext x y
  simp only [trEn, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [← (splitAt h e).symm.sum_comp, Fintype.sum_prod_type]
  simp only [split_pair, Equiv.apply_symm_apply]
  have key : ∀ (u : Fin m → e) (w : Fin r → e),
      (∏ i, θ ((splitAt h c x).1 i, u i)) * ψ (fun j => ((splitAt h c x).2 j, w j)) *
        star ((∏ i, θ ((splitAt h c y).1 i, u i)) * ψ (fun j => ((splitAt h c y).2 j, w j))) =
      (∏ i, θ ((splitAt h c x).1 i, u i) * star (θ ((splitAt h c y).1 i, u i))) *
        (ψ (fun j => ((splitAt h c x).2 j, w j)) * star (ψ (fun j => ((splitAt h c y).2 j, w j)))) := by
    intro u w
    rw [star_mul', star_prod, Finset.prod_mul_distrib]
    ring
  simp only [key]
  rw [← Finset.sum_mul_sum, hψ]
  congr 1
  rw [← Fintype.prod_sum (fun i x' => θ ((splitAt h c x).1 i, x') * star (θ ((splitAt h c y).1 i, x')))]
  exact Finset.prod_congr rfl fun i _ => hθ _ _

lemma trace_kraus {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (X : Matrix α α ℂ) :
    (f X).trace = X.trace := by
  rw [hK.1, Matrix.trace_sum]
  simp only [Matrix.trace_mul_comm (K _ * X), ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK.2, Matrix.one_mul]

/-- The Choi state of a Kraus map on `n` sites is `S Sᴴ`. -/
lemma choiSites_eq_of_kraus {n : ℕ} {ι : Type} [Fintype ι] {N : SupOp (Fin n → a) (Fin n → b)}
    {K : ι → Matrix (Fin n → b) (Fin n → a) ℂ} (hK : IsKraus N K) :
    choiSites N = (Matrix.of fun (z : Fin n → b × a) (l : ι) =>
        ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ * K l (fun i => (z i).1) (fun i => (z i).2)) *
      (Matrix.of fun (z : Fin n → b × a) (l : ι) =>
        ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ * K l (fun i => (z i).1) (fun i => (z i).2))ᴴ := by
  have hs : ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card (Fin n → a) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  ext z w
  simp only [choiSites, Matrix.of_apply, hK.1, Matrix.sum_apply, mul_single_mul_apply']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hs]
  ring

lemma choiSites_psd_trace [Nonempty a] {n : ℕ} {ι : Type} [Fintype ι] {N : SupOp (Fin n → a) (Fin n → b)}
    {K : ι → Matrix (Fin n → b) (Fin n → a) ℂ} (hK : IsKraus N K) :
    (choiSites N).PosSemidef ∧ (choiSites N).trace = 1 := by
  refine ⟨by rw [choiSites_eq_of_kraus hK]; exact Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
  simp only [Matrix.trace, Matrix.diag, choiSites, Matrix.of_apply]
  rw [← Finset.mul_sum, sum_pairs (fun z => N (Matrix.single (fun i => (z i).2) (fun i => (z i).2) 1)
    (fun i => (z i).1) (fun i => (z i).1))]
  rw [Finset.sum_comm]
  have : ∀ y : Fin n → a, ∑ x : Fin n → b, N (Matrix.single y y 1) x x = 1 := by
    intro y
    have := trace_kraus hK (Matrix.single y y 1)
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this]
    simp [Matrix.single_apply]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- The single-site Choi state of a Kraus map is PSD with unit trace. -/
lemma choi_psd_trace [Nonempty a] {ι : Type} [Fintype ι] {Φ : SupOp a b} {K : ι → Matrix b a ℂ}
    (hK : IsKraus Φ K) : (choi Φ).PosSemidef ∧ (choi Φ).trace = 1 := by
  have hs : ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card a : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hJ : choi Φ = (Matrix.of fun (p : b × a) (l : ι) =>
        ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * K l p.1 p.2) *
      (Matrix.of fun (p : b × a) (l : ι) => ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * K l p.1 p.2)ᴴ := by
    ext p p'
    simp only [choi, Matrix.of_apply, hK.1, Matrix.sum_apply, mul_single_mul_apply']
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hs]
    ring
  refine ⟨by rw [hJ]; exact Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
  simp only [Matrix.trace, Matrix.diag, choi, Matrix.of_apply]
  rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ x : a, ∑ y : b, Φ (Matrix.single x x 1) y y = 1 := by
    intro x
    have := trace_kraus hK (Matrix.single x x 1)
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this]
    simp [Matrix.single_apply]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

lemma permConj_permConj {n : ℕ} (σ π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    permConj σ (permConj π X) = permConj (σ * π) X := by
  simp only [permConj, ← permMat_mul', Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma permConj_ketBra' {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → c) → ℂ) :
    permConj π (ketBra f f) = ketBra (permMat (c := c) π *ᵥ f) (permMat (c := c) π *ᵥ f) := by
  have hP : permMat (c := c) π *ᵥ f = fun x => f (x ∘ π) := by
    ext x
    simp [permMat, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq']
  rw [hP]
  ext z z'
  simp only [permConj, permMat, ketBra, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  simp [ite_mul, Finset.sum_ite_eq']

lemma trEn_smul_sum {n : ℕ} {e ι : Type} [Fintype e] [DecidableEq e] [Fintype ι] (k : ℂ)
    (X : ι → Matrix (Fin n → c × e) (Fin n → c × e) ℂ) :
    trEn (k • ∑ i, X i) = k • ∑ i, trEn (X i) := by
  ext x y
  simp only [trEn, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm


section P2

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The site operator `1_B ⊗ R ⊗ 1_E` followed by the regrouping `((y, x), e) ↦ (y, (x, e))`. -/
def siteOp (R : Matrix a a ℂ) : Matrix (b × (a × E)) ((b × a) × E) ℂ :=
  fun p q => (if p.1 = q.1.1 then 1 else 0) * R p.2.1 q.1.2 * (if p.2.2 = q.2 then 1 else 0)

lemma siteOp_mulVec (R : Matrix a a ℂ) (v : (b × a) × E → ℂ) (y : b) (x'' : a) (e : E) :
    (siteOp (b := b) (E := E) R *ᵥ v) (y, (x'', e)) = ∑ x', R x'' x' * v ((y, x'), e) := by
  simp only [Matrix.mulVec, dotProduct, siteOp, Fintype.sum_prod_type]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma prod_ite_eq_fun {n : ℕ} {α : Type} [DecidableEq α] (f g : Fin n → α) :
    ∏ i, (if f i = g i then (1 : ℂ) else 0) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma siteOpPow_mulVec (R : Matrix a a ℂ) {n : ℕ} (v : (Fin n → (b × a) × E) → ℂ)
    (p : Fin n → b × (a × E)) :
    (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) *ᵥ v) p =
      ∑ xs : Fin n → a, (∏ i, R (p i).2.1 (xs i)) * v (fun i => (((p i).1, xs i), (p i).2.2)) := by
  simp only [Matrix.mulVec, dotProduct, piTensor, Matrix.of_apply]
  rw [sum_pairs, sum_pairs]
  simp only [siteOp, Finset.prod_mul_distrib, prod_ite_eq_fun]
  -- collapse the `b`-strings
  rw [Finset.sum_eq_single (fun i => (p i).1)]
  · simp only [if_pos rfl, one_mul]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [Finset.sum_eq_single (fun i => (p i).2.2)]
    · simp
    · intro e _ he
      simp [Ne.symm he]
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun xs _ => Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg (fun h => hy h.symm)]
    simp
  · simp

lemma siteOpPow_star_sum (R : Matrix a a ℂ) {n : ℕ} (G : (Fin n → (b × a) × E) → ℂ)
    (q : Fin n → b × (a × E)) :
    ∑ z, star (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) q z) * G z =
      ∑ xs : Fin n → a, (∏ i, star (R (q i).2.1 (xs i))) *
        G (fun i => (((q i).1, xs i), (q i).2.2)) := by
  have h := siteOpPow_mulVec (b := b) (E := E) R (fun z => star (G z)) q
  simp only [Matrix.mulVec, dotProduct] at h
  have h2 := congrArg star h
  simp only [star_sum, star_mul', star_star, star_prod] at h2
  exact h2

lemma siteOpPow_conj_apply (R : Matrix a a ℂ) {n : ℕ}
    (X : Matrix (Fin n → (b × a) × E) (Fin n → (b × a) × E) ℂ) (p q : Fin n → b × (a × E)) :
    (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) * X *
      (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R))ᴴ) p q =
      ∑ xs : Fin n → a, ∑ xs' : Fin n → a, (∏ i, R (p i).2.1 (xs i)) *
        (∏ i, star (R (q i).2.1 (xs' i))) *
        X (fun i => (((p i).1, xs i), (p i).2.2)) (fun i => (((q i).1, xs' i), (q i).2.2)) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  have h1 : ∀ z', (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) * X) p z' =
      ∑ xs : Fin n → a, (∏ i, R (p i).2.1 (xs i)) * X (fun i => (((p i).1, xs i), (p i).2.2)) z' := by
    intro z'
    rw [Matrix.mul_apply]
    exact siteOpPow_mulVec (b := b) (E := E) R (fun z => X z z') p
  simp only [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xs _ => ?_
  have h2 := siteOpPow_star_sum (b := b) (E := E) R
    (fun z' => X (fun i => (((p i).1, xs i), (p i).2.2)) z') q
  calc ∑ z', (∏ i, R (p i).2.1 (xs i)) * X (fun i => (((p i).1, xs i), (p i).2.2)) z' *
        star (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) q z')
      = (∏ i, R (p i).2.1 (xs i)) * ∑ z', star (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) q z') *
          X (fun i => (((p i).1, xs i), (p i).2.2)) z' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ => by ring
    _ = _ := by rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun xs' _ => by ring

lemma permMat_siteOpPow (R : Matrix a a ℂ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permMat (c := b × (a × E)) π * piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) =
      piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) * permMat (c := (b × a) × E) π := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [permMat_apply', ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (z ∘ π.symm)]
  · rw [if_pos (by funext i; simp)]
    simp only [piTensor, Matrix.of_apply, Function.comp_apply]
    rw [← Equiv.prod_comp π (fun i => siteOp R (x i) (z (π.symm i)))]
    simp only [Equiv.symm_apply_apply]
  · intro w _ hw
    rw [if_neg]
    intro h
    apply hw
    rw [h]
    funext i
    simp
  · simp

/-- Splitting a product over the sites. -/
lemma prod_splitAt {n m r : ℕ} (h : n = m + r) (F : Fin n → ℂ) :
    ∏ i, F i = (∏ j, (splitAt h ℂ F).1 j) * ∏ k, (splitAt h ℂ F).2 k := by
  subst h
  rw [Fin.prod_univ_add]
  rfl

/-- Kraus maps are linear in the matrix units. -/
lemma kraus_linear {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (X : Matrix α α ℂ) :
    f X = ∑ x, ∑ x', X x x' • f (Matrix.single x x' 1) := by
  simp only [hK.1, Finset.smul_sum]
  simp only [conj_eq_sum_single _ X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_comm

/-- The site operator applied to a split product vector. -/
lemma siteOpPow_mulVec_split (R : Matrix a a ℂ) {n m k : ℕ} (h : n = m + k)
    (θ0 : (b × a) × E → ℂ) (ω : (Fin k → (b × a) × E) → ℂ) (p : Fin n → b × (a × E)) :
    (piTensor (fun _ : Fin n => siteOp (b := b) (E := E) R) *ᵥ
      (fun x => (∏ i, θ0 ((splitAt h ((b × a) × E) x).1 i)) * ω (splitAt h ((b × a) × E) x).2)) p =
      (∏ i, (siteOp (b := b) (E := E) R *ᵥ θ0) ((splitAt h (b × (a × E)) p).1 i)) *
        (piTensor (fun _ : Fin k => siteOp (b := b) (E := E) R) *ᵥ ω) ((splitAt h (b × (a × E)) p).2) := by
  rw [siteOpPow_mulVec, siteOpPow_mulVec]
  rw [← (splitAt h a).symm.sum_comp, Fintype.sum_prod_type]
  have hR : ∀ xs : Fin n → a, ∏ i, R (p i).2.1 (xs i) =
      (∏ j, R ((splitAt h (b × (a × E)) p).1 j).2.1 ((splitAt h a xs).1 j)) *
        ∏ l, R ((splitAt h (b × (a × E)) p).2 l).2.1 ((splitAt h a xs).2 l) :=
    fun xs => prod_splitAt h (fun i => R (p i).2.1 (xs i))
  simp only [hR, Equiv.apply_symm_apply]
  have hS : ∀ xs : Fin n → a,
      (splitAt h ((b × a) × E) (fun i => (((p i).1, xs i), (p i).2.2))).1 =
        fun j => ((((splitAt h (b × (a × E)) p).1 j).1, (splitAt h a xs).1 j),
          ((splitAt h (b × (a × E)) p).1 j).2.2) := fun xs => rfl
  have hS2 : ∀ xs : Fin n → a,
      (splitAt h ((b × a) × E) (fun i => (((p i).1, xs i), (p i).2.2))).2 =
        fun l => ((((splitAt h (b × (a × E)) p).2 l).1, (splitAt h a xs).2 l),
          ((splitAt h (b × (a × E)) p).2 l).2.2) := fun xs => rfl
  simp only [hS, hS2, Equiv.apply_symm_apply]
  have hθ : ∀ q : b × (a × E), (siteOp (b := b) (E := E) R *ᵥ θ0) q =
      ∑ x', R q.2.1 x' * θ0 ((q.1, x'), q.2.2) := fun q => siteOp_mulVec R θ0 q.1 q.2.1 q.2.2
  simp only [hθ]
  rw [Fintype.prod_sum]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma reorder4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (T : α → β → γ → δ → ℂ) :
    ∑ x, ∑ e, ∑ y, ∑ z, T x e y z = ∑ y, ∑ z, ∑ x, ∑ e, T x e y z := by
  calc ∑ x, ∑ e, ∑ y, ∑ z, T x e y z = ∑ x, ∑ y, ∑ e, ∑ z, T x e y z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ e, ∑ z, T x e y z := Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ z, ∑ e, T x e y z :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, ∑ e, T x e y z :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm

end P2

end ExB

open ExB in
/-- Proposition 2, Eq. (47), p. 12: a Choi-almost-iid channel maps iid inputs to almost-iid
outputs, `𝒩(ρ_A^{⊗n}) ∈ 𝒮_n(ℋ_B, Φ(ρ_A)^{⊗(n−r)})`. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (N : SupOp (Fin n → a) (Fin n → b))
    (hN : IsChoiAlmostIID n r Φ N) (ρ : Matrix a a ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    IsAlmostIIDState n r (Φ ρ) (N (tensorPow n ρ)) := by
  classical
  obtain ⟨hNcptp, E0, _, _, θ0, ρ0, hθ0u, hθ0tr, hρ0d, hρ0tr, hρ0perm, hρ0supp⟩ := hN
  obtain ⟨ιΦ, _, K, hK⟩ := isKraus_of_isCPTP hΦ
  obtain ⟨ιN, _, KN, hKN⟩ := isKraus_of_isCPTP hNcptp
  obtain ⟨S, hS⟩ := psd_factor ρᵀ hρ.1.transpose
  set s : ℂ := ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) with hs
  have hss : s * star s = (Fintype.card a : ℂ) := by
    rw [hs, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  let R : Matrix a a ℂ := s • Sᴴ
  have hRR : ∀ x1 x2, ∑ x'', R x'' x1 * star (R x'' x2) = (Fintype.card a : ℂ) * ρ x1 x2 := by
    intro x1 x2
    have h1 : ρ x1 x2 = (S * Sᴴ) x2 x1 := by
      rw [← hS]; rfl
    rw [h1, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x'' _ => ?_
    simp only [R, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_mul',
      star_star]
    rw [← hss]
    ring
  -- entries of the given purification and extension
  have hθ0 : ∀ p p' : b × a, ∑ e, θ0 (p, e) * star (θ0 (p', e)) = choi Φ p p' := by
    intro p p'
    have := congrFun (congrFun hθ0tr p) p'
    simpa [WildeQIT.partialTraceRight, ketBra, Matrix.vecMulVec_apply] using this
  have hρ0 : ∀ z w : Fin n → b × a,
      ∑ e : Fin n → E0, ρ0 (fun i => (z i, e i)) (fun i => (w i, e i)) = choiSites N z w := by
    intro z w
    have := congrFun (congrFun hρ0tr z) w
    simpa [trEn] using this
  -- the new purification and extension
  let θ' : b × (a × E0) → ℂ := siteOp (b := b) (E := E0) R *ᵥ θ0
  let M := piTensor (fun _ : Fin n => siteOp (b := b) (E := E0) R)
  have hθ' : ∀ y y' : b, ∑ q : a × E0, θ' (y, q) * star (θ' (y', q)) = Φ ρ y y' := by
    intro y y'
    have step1 : ∑ q : a × E0, θ' (y, q) * star (θ' (y', q)) =
        ∑ x'' : a, ∑ e : E0, ∑ x1 : a, ∑ x2 : a,
          R x'' x1 * θ0 ((y, x1), e) * (star (R x'' x2) * star (θ0 ((y', x2), e))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun e _ => ?_
      have h1 : θ' (y, (x'', e)) = ∑ x', R x'' x' * θ0 ((y, x'), e) := siteOp_mulVec R θ0 y x'' e
      have h2 : θ' (y', (x'', e)) = ∑ x', R x'' x' * θ0 ((y', x'), e) :=
        siteOp_mulVec R θ0 y' x'' e
      rw [h1, h2, star_sum, Finset.sum_mul_sum]
      simp only [star_mul']
    rw [step1, reorder4, kraus_linear hK ρ]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
    have e1 : ∑ x'', ∑ e, R x'' x1 * θ0 ((y, x1), e) * (star (R x'' x2) * star (θ0 ((y', x2), e))) =
        (∑ x'', R x'' x1 * star (R x'' x2)) * (∑ e, θ0 ((y, x1), e) * star (θ0 ((y', x2), e))) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun e _ => by ring
    rw [e1, hRR, hθ0]
    simp only [choi, Matrix.of_apply]
    rw [← mul_assoc, mul_assoc (Fintype.card a : ℂ), mul_comm (ρ x1 x2), ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  have hM : ∀ X : Matrix (Fin n → (b × a) × E0) (Fin n → (b × a) × E0) ℂ,
      ∀ y y' : Fin n → b, trEn (M * X * Mᴴ) y y' =
        ∑ xs : Fin n → a, ∑ xs' : Fin n → a,
          (∑ x'' : Fin n → a, (∏ i, R (x'' i) (xs i)) * ∏ i, star (R (x'' i) (xs' i))) *
          ∑ e : Fin n → E0, X (fun i => ((y i, xs i), e i)) (fun i => ((y' i, xs' i), e i)) := by
    intro X y y'
    have h1 : trEn (M * X * Mᴴ) y y' = ∑ w : Fin n → a × E0,
        (M * X * Mᴴ) (fun i => (y i, w i)) (fun i => (y' i, w i)) := rfl
    rw [h1, sum_pairs (fun w : Fin n → a × E0 =>
      (M * X * Mᴴ) (fun i => (y i, w i)) (fun i => (y' i, w i)))]
    have h2 : ∀ (x'' : Fin n → a) (e : Fin n → E0),
        (M * X * Mᴴ) (fun i => (y i, (x'' i, e i))) (fun i => (y' i, (x'' i, e i))) =
          ∑ xs : Fin n → a, ∑ xs' : Fin n → a, (∏ i, R (x'' i) (xs i)) *
            (∏ i, star (R (x'' i) (xs' i))) *
            X (fun i => ((y i, xs i), e i)) (fun i => ((y' i, xs' i), e i)) :=
      fun x'' e => siteOpPow_conj_apply R X _ _
    simp only [h2]
    rw [reorder4]
    refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun xs' _ => ?_
    rw [Finset.sum_mul_sum]
  have htrEn : trEn (M * ρ0 * Mᴴ) = N (tensorPow n ρ) := by
    ext y y'
    rw [hM ρ0 y y', kraus_linear hKN (tensorPow n ρ)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun xs' _ => ?_
    rw [hρ0]
    have e1 : ∑ x'' : Fin n → a, (∏ i, R (x'' i) (xs i)) * ∏ i, star (R (x'' i) (xs' i)) =
        ∏ i, ((Fintype.card a : ℂ) * ρ (xs i) (xs' i)) := by
      simp only [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun i x => R x (xs i) * star (R x (xs' i)))]
      exact Finset.prod_congr rfl fun i _ => hRR _ _
    rw [e1]
    simp only [choiSites, Matrix.of_apply, tensorPow, piTensor, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
    push_cast
    have hc : ((Fintype.card a : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
    field_simp
  refine ⟨a × E0, inferInstance, inferInstance, θ', M * ρ0 * Mᴴ, ?_, ?_, ?_, htrEn, ?_, ?_⟩
  · -- unit vector
    show ∑ p, star (θ' p) * θ' p = 1
    rw [Fintype.sum_prod_type]
    have : ∀ y : b, ∑ q : a × E0, star (θ' (y, q)) * θ' (y, q) = Φ ρ y y := by
      intro y
      rw [← hθ' y y]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    simp only [this]
    have := trace_kraus hK ρ
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this]
    exact hρ.2
  · -- purification
    ext y y'
    simp only [WildeQIT.partialTraceRight, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    exact hθ' y y'
  · -- density operator
    refine ⟨hρ0d.1.mul_mul_conjTranspose_same M, ?_⟩
    rw [← trace_trEn, htrEn, trace_kraus hKN]
    simp only [Matrix.trace, Matrix.diag, tensorPow, piTensor, Matrix.of_apply]
    rw [← Fintype.prod_sum (fun (_ : Fin n) x => ρ x x)]
    have : ∑ x, ρ x x = 1 := hρ.2
    simp [this]
  · -- permutation invariance
    intro π
    have hcomm := permMat_siteOpPow (b := b) (E := E0) R π
    have hcomm' : Mᴴ * (permMat (c := b × (a × E0)) π)ᴴ =
        (permMat (c := (b × a) × E0) π)ᴴ * Mᴴ := by
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul]
      exact congrArg Matrix.conjTranspose hcomm
    have h3 : permMat (c := (b × a) × E0) π * ρ0 * (permMat (c := (b × a) × E0) π)ᴴ = ρ0 :=
      hρ0perm π
    show permMat (c := b × (a × E0)) π * (M * ρ0 * Mᴴ) * (permMat (c := b × (a × E0)) π)ᴴ =
      M * ρ0 * Mᴴ
    calc permMat (c := b × (a × E0)) π * (M * ρ0 * Mᴴ) * (permMat (c := b × (a × E0)) π)ᴴ
        = (permMat (c := b × (a × E0)) π * M) * ρ0 * (Mᴴ * (permMat (c := b × (a × E0)) π)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (M * permMat (c := (b × a) × E0) π) * ρ0 *
          ((permMat (c := (b × a) × E0) π)ᴴ * Mᴴ) := by
          rw [hcomm, hcomm']
      _ = M * (permMat (c := (b × a) × E0) π * ρ0 * (permMat (c := (b × a) × E0) π)ᴴ) * Mᴴ := by
          simp only [Matrix.mul_assoc]
      _ = M * ρ0 * Mᴴ := by rw [h3]
  · -- support
    rintro v ⟨w, rfl⟩
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hu : ρ0 *ᵥ (Mᴴ *ᵥ w) ∈ Submodule.span ℂ (defectSet n (n - r) θ0) :=
      hρ0supp ⟨Mᴴ *ᵥ w, by rw [Matrix.toLin'_apply]⟩
    have key : ∀ u ∈ Submodule.span ℂ (defectSet n (n - r) θ0),
        M *ᵥ u ∈ Submodule.span ℂ (defectSet n (n - r) θ') := by
      intro u hu'
      induction hu' using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨k, h, π, ω, rfl⟩ := hg
        refine Submodule.subset_span
          ⟨k, h, π, piTensor (fun _ : Fin k => siteOp (b := b) (E := E0) R) *ᵥ ω, ?_⟩
        rw [Matrix.mulVec_mulVec, ← permMat_siteOpPow, ← Matrix.mulVec_mulVec]
        congr 1
        funext p
        exact siteOpPow_mulVec_split R h θ0 ω p
      | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
    exact key _ hu
