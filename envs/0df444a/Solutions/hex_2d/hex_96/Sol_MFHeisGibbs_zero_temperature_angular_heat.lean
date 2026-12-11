-- Prove2me | solution 1 for MFHeisGibbs.zero_temperature_angular_heat
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T07:00:15.910711+00:00
-- url     : https://prove2.me/submissions/70c5352a-5bc4-4298-b012-45385658ee5b

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
noncomputable section
set_option maxHeartbeats 2400000
section
section
open scoped Kronecker
namespace Matrix
def kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B
section KroneckerSum
variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
theorem kroneckerSum_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by rfl
end KroneckerSum
section KroneckerCommutation
theorem submatrix_prodComm_kronecker_of_commute {R m n p q : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix p q R) (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact (hcomm im jn ip jq).eq
@[simp, grind =]
theorem submatrix_swap_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B fun _ _ _ _ ↦ Commute.all _ _
theorem submatrix_prodComm_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A :=
  submatrix_swap_kronecker A B
end KroneckerCommutation
end Matrix
namespace Matrix
section KroneckerSumCalculus
theorem commute_kronecker_one_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
end KroneckerSumCalculus
end Matrix
end
end
section
section
open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.Operator MatrixOrder
namespace Matrix
protected theorem linftyOpCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.linftyOpNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))
namespace Norms.Operator
attribute [scoped instance] Matrix.linftyOpCompleteSpace
end Norms.Operator
section EntrySeries
variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
theorem exp_series_hasSum_exp_apply {l : Type*} [Fintype l] [DecidableEq l]
    (M : Matrix l l R) (i j : l) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M^k) i j) (exp M i j) := by
  let e := Matrix.entryLinearMap ℚ R i j
  have he : Continuous e := continuous_id.matrix_elem i j
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) M).map e.toAddMonoidHom he
  refine h.congr (fun k ↦ ?_)
  simp [e]
theorem exp_apply_eq_of_forall_pow_apply_eq {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (M : Matrix p p R) (N : Matrix q q R) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) : exp M i j = exp N u v := by
  have h := exp_series_hasSum_exp_apply M i j
  simp only [hp] at h
  exact h.unique (exp_series_hasSum_exp_apply N u v)
end EntrySeries
variable {n : Type*} [Fintype n] [DecidableEq n] {𝕂 : Type*} [RCLike 𝕂]
end Matrix
end
end
section
section
noncomputable section
open NormedSpace
open scoped ComplexOrder Kronecker MatrixOrder
namespace Matrix
section SiteSplit
variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]
def piSplitRight (i : ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) × α i :=
  (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _)
theorem piSplitRight_def (i : ι) (α : ι → Type*) :
    piSplitRight i α = (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _) := by rfl
@[simp, grind =] theorem piSplitRight_apply_fst (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).1 = fun j : {j : ι // j ≠ i} ↦ σ j.1 := by rfl
@[simp, grind =] theorem piSplitRight_apply_snd (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).2 = σ i := by rfl
@[simp, grind =] theorem piSplitRight_symm_apply_self (i : ι)
    (τ : ∀ j : {j : ι // j ≠ i}, α j) (a : α i) :
    (piSplitRight i α).symm (τ, a) i = a := by simp [piSplitRight_def]
@[simp, grind =] theorem piSplitRight_symm_apply_ne {i j : ι} (hj : j ≠ i)
    (τ : ∀ k : {k : ι // k ≠ i}, α k) (a : α i) :
    (piSplitRight i α).symm (τ, a) j = τ ⟨j, hj⟩ := by simp [piSplitRight_def, hj]
def sitePerm {R : Type*} (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    Matrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
      ((∀ j : {j : ι // j ≠ i}, α j) × α i) R :=
  X.submatrix (piSplitRight i α).symm (piSplitRight i α).symm
@[simp, grind =] theorem sitePerm_apply {R : Type*} (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) (p q : (∀ j : {j : ι // j ≠ i}, α j) × α i) :
    sitePerm i X p q = X ((piSplitRight i α).symm p) ((piSplitRight i α).symm q) := by rfl
private lemma sitePerm_injective {R : Type*} (i : ι) :
    Function.Injective (sitePerm (R := R) (α := α) i) := by
  intro X Y h
  ext x y
  simpa only [sitePerm_apply, Equiv.symm_apply_apply] using
    congrFun (congrFun h (piSplitRight i α x)) (piSplitRight i α y)
theorem sitePerm_mul {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [∀ j, Fintype (α j)]
    (i : ι) (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X * Y) = sitePerm i X * sitePerm i Y := by
  ext p q; simp only [sitePerm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (piSplitRight i α).symm _).symm
end SiteSplit
section SiteSplitAnalysis
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [RCLike 𝕜]
private lemma exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : n ≃ m) (X : Matrix m m 𝕜) :
    exp (X.submatrix e e) = (exp X).submatrix e e := by
  ext p q
  refine exp_apply_eq_of_forall_pow_apply_eq (X.submatrix e e) X p q (e p) (e q) fun k ↦ ?_
  have hpow : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
    induction k with
    | zero => ext a b; simp [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b; simp only [submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e fun j ↦ (X ^ k) (e a) j * X j (e b)
  rw [hpow, submatrix_apply]
private lemma exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) :
    exp (A ⊗ₖ (1 : Matrix n n 𝕜)) = exp A ⊗ₖ (1 : Matrix n n 𝕜) := by
  have hpow (k : ℕ) :
      (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n 𝕜) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := exp_series_hasSum_exp_apply
    (A ⊗ₖ (1 : Matrix n n 𝕜)) (i₁, i₂) (j₁, j₂)
  simp_rw [hpow, kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases hij : i₂ = j₂ <;>
    simp only [hij, ↓reduceIte, mul_one, mul_zero, smul_zero] at hsum ⊢
  · exact hsum.unique (exp_series_hasSum_exp_apply A i₁ j₁)
  · exact hsum.unique hasSum_zero
private lemma exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) :
    exp ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ exp B := by
  rw [← submatrix_prodComm_kronecker B (1 : Matrix m m 𝕜), exp_submatrix_equiv,
    exp_kronecker_one, submatrix_prodComm_kronecker]
@[simp] theorem exp_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    exp (sitePerm i X) = sitePerm i (exp X) := exp_submatrix_equiv (piSplitRight i α).symm X
end SiteSplitAnalysis
section SubsystemLift
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, DecidableEq (α j)]
def subsystemLift [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix (∀ j, α j) (∀ j, α j) R :=
  ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
    A).submatrix (piSplitRight i α) (piSplitRight i α)
theorem subsystemLift_def [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i A =
      ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
        A).submatrix (piSplitRight i α) (piSplitRight i α) := by rfl
@[simp, grind =] theorem subsystemLift_apply [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) (σ τ : ∀ j, α j) :
    subsystemLift i A σ τ = if ∀ j, j ≠ i → σ j = τ j then A (σ i) (τ i) else 0 := by
  have hfun : ((fun j : {j : ι // j ≠ i} ↦ σ j.1) = (fun j : {j : ι // j ≠ i} ↦ τ j.1)) ↔
      ∀ j, j ≠ i → σ j = τ j := by
    simp [funext_iff]
  simp [subsystemLift_def, Matrix.one_apply, hfun]
@[simp] theorem sitePerm_subsystemLift_self [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    sitePerm i (subsystemLift i A) =
      (1 : Matrix (∀ j : {j : ι // j ≠ i}, α j)
        (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ A := by
  ext p q; simp [sitePerm_apply, subsystemLift_def]
@[simp] theorem subsystemLift_zero [MulZeroOneClass R] (i : ι) :
    subsystemLift i (0 : Matrix (α i) (α i) R) = 0 := by ext; simp
@[simp] theorem subsystemLift_one [MulZeroOneClass R] (i : ι) :
    subsystemLift i (1 : Matrix (α i) (α i) R) = 1 := by
  ext σ τ; simp only [subsystemLift_apply, Matrix.one_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · by_cases hi : σ i = τ i
    · have hst : σ = τ := funext fun j ↦ if hj : j = i then hj.symm ▸ hi else h j hj
      subst hst; simp
    · simp [hi, show σ ≠ τ from fun heq ↦ hi (congrFun heq i)]
  · simp [h, show σ ≠ τ from fun heq ↦ h fun j _ ↦ congrFun heq j]
@[simp] theorem subsystemLift_add [NonAssocSemiring R] (i : ι) (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A + B) = subsystemLift i A + subsystemLift i B := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_smul {S : Type*} [MulZeroOneClass R] [SMulZeroClass S R]
    (i : ι) (c : S) (A : Matrix (α i) (α i) R) :
    subsystemLift i (c • A) = c • subsystemLift i A := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_mul [Semiring R] [∀ j, Fintype (α j)] (i : ι)
    (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A * B) = subsystemLift i A * subsystemLift i B := by
  apply sitePerm_injective i; simp only [sitePerm_mul, sitePerm_subsystemLift_self]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  by_cases h : τ₁ = τ₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h]
end SubsystemLift
section MultiKronecker
variable {ι R : Type*} {α : ι → Type*}
section PiKronecker
variable [Fintype ι]
def piKronecker [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := of fun σ τ ↦ ∏ i, M i (σ i) (τ i)
@[simp, grind =] theorem piKronecker_apply [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R)
    (σ τ : ∀ i, α i) : piKronecker M σ τ = ∏ i, M i (σ i) (τ i) := by rfl
@[simp] theorem piKronecker_one [CommMonoidWithZero R] [∀ i, DecidableEq (α i)] :
    piKronecker (fun i ↦ (1 : Matrix (α i) (α i) R)) = 1 := by
  classical
  ext σ τ; by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simpa [piKronecker_apply, Matrix.one_apply, h] using
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
theorem piKronecker_mul [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (α i)]
    (M N : ∀ i, Matrix (α i) (α i) R) :
    piKronecker M * piKronecker N = piKronecker (fun i ↦ M i * N i) := by
  ext σ τ; simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ M i (σ i) k * N i k (τ i)).symm
@[simp] theorem piKronecker_conjTranspose [CommMonoid R] [StarMul R]
    (M : ∀ i, Matrix (α i) (α i) R) :
    (piKronecker M)ᴴ = piKronecker (fun i ↦ (M i)ᴴ) := by ext σ τ; simp [star_prod]
theorem sitePerm_piKronecker [DecidableEq ι] [CommMonoid R] (i : ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (piKronecker M) =
      piKronecker (fun j : {j : ι // j ≠ i} ↦ M j.1) ⊗ₖ M i := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, piKronecker_apply, kronecker_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitRight_symm_apply_self,
    piSplitRight_symm_apply_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [piSplitRight_symm_apply_ne j.2, piSplitRight_symm_apply_ne j.2]
private lemma piKronecker_eq_one_of_isEmpty [CommMonoidWithZero R] [∀ i, DecidableEq (α i)]
    [IsEmpty ι] (M : ∀ i, Matrix (α i) (α i) R) : piKronecker M = 1 := by
  ext σ τ; simp [show σ = τ from funext fun i ↦ (IsEmpty.false i).elim, Matrix.one_apply]
end PiKronecker
section MultiKroneckerSum
variable [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)]
def multiKroneckerSum [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := ∑ i, subsystemLift i (U i)
theorem multiKroneckerSum_def [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum U = ∑ i, subsystemLift i (U i) := by rfl
private lemma sitePerm_subsystemLift_of_ne [MulZeroOneClass R] {i k : ι} (hk : k ≠ i)
    (A : Matrix (α k) (α k) R) :
    sitePerm i (subsystemLift k A) =
      subsystemLift (ι := {j : ι // j ≠ i}) ⟨k, hk⟩ A ⊗ₖ
        (1 : Matrix (α i) (α i) R) := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, subsystemLift_apply, kronecker_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have hiff : (∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
          (piSplitRight i α).symm (τ₂, a₁) j) ↔
        ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j :=
      ⟨fun h j hjk ↦ by simpa [j.2] using h j.1 (fun heq ↦ hjk (Subtype.ext heq)),
       fun h j hjk ↦ if hji : j = i then by subst hji; simp else by
         simpa [hji] using h ⟨j, hji⟩ (fun heq ↦ hjk (congrArg Subtype.val heq))⟩
    by_cases hcond : ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j
    · simp only [eq_true hcond, eq_true (hiff.mpr hcond), ↓reduceIte,
        piSplitRight_symm_apply_ne hk, mul_one]
    · simp only [eq_false hcond, eq_false (mt hiff.mp hcond), ↓reduceIte, zero_mul]
  · simp [ha, eq_false fun h : ∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
      (piSplitRight i α).symm (τ₂, a₂) j ↦ ha (by simpa using h i hk.symm)]
theorem sitePerm_multiKroneckerSum [Semiring R] (i : ι) (U : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (multiKroneckerSum U) =
      kroneckerSum (multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.1)) (U i) := by
  rw [multiKroneckerSum_def, kroneckerSum_def, multiKroneckerSum_def,
    show sitePerm i (∑ k, subsystemLift k (U k)) =
      ∑ k, sitePerm i (subsystemLift k (U k)) by ext p q; simp [Matrix.sum_apply],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sitePerm_subsystemLift_self, add_comm,
    show (∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1)) ⊗ₖ
        (1 : Matrix (α i) (α i) R) =
      ∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1) ⊗ₖ (1 : Matrix (α i) (α i) R) by
      ext p q; simp [Matrix.sum_apply, Finset.sum_mul]]
  congr 1; exact (Finset.sum_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.ne_of_mem_erase hk⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ (sitePerm_subsystemLift_of_ne j.2 (U j.1)).symm).symm
end MultiKroneckerSum
section ExpLog
variable {𝕜 : Type*} [RCLike 𝕜]
theorem exp_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    exp (kroneckerSum A B) = exp A ⊗ₖ exp B := by
  rw [kroneckerSum_def, Matrix.exp_add_of_commute _ _ (commute_kronecker_one_one_kronecker A B),
    exp_kronecker_one, exp_one_kronecker, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
theorem exp_multiKroneckerSum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] (U : ∀ i, Matrix (α i) (α i) 𝕜) :
    exp (multiKroneckerSum U) = piKronecker (fun i ↦ exp (U i)) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [show multiKroneckerSum U = 0 by simp [multiKroneckerSum_def],
      NormedSpace.exp_zero, piKronecker_eq_one_of_isEmpty]
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    apply sitePerm_injective i₀
    rw [← exp_sitePerm, sitePerm_multiKroneckerSum, exp_kroneckerSum,
      ih _ (by rw [Fintype.card_subtype_compl, hn]; simp), sitePerm_piKronecker]
end ExpLog
end MultiKronecker
end Matrix
end
end
end
section
section
namespace QuantumInformation
open scoped Matrix
section SubsystemLiftAndBond
theorem subsystemLift_eq_piKronecker_update {ι R : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)] [CommMonoidWithZero R]
    (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix.subsystemLift i A =
      Matrix.piKronecker (Function.update (fun j ↦ (1 : Matrix (α j) (α j) R)) i A) := by
  ext x y
  rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  split_ifs with hxy
  · rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hji
      rw [Function.update_of_ne hji, hxy j hji, Matrix.one_apply_eq]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · push Not at hxy
    obtain ⟨j, hji, hne⟩ := hxy
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    rw [Function.update_of_ne hji, Matrix.one_apply_ne hne]
def subsystemLiftAlgHom {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι) :
    Matrix (α i) (α i) R →ₐ[R] Matrix (∀ j, α j) (∀ j, α j) R where
  toFun := Matrix.subsystemLift i
  map_one' := Matrix.subsystemLift_one i
  map_mul' := Matrix.subsystemLift_mul i
  map_zero' := Matrix.subsystemLift_zero i
  map_add' := Matrix.subsystemLift_add i
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.subsystemLift_smul, Matrix.subsystemLift_one]
@[simp]
theorem subsystemLiftAlgHom_apply {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    subsystemLiftAlgHom i A = Matrix.subsystemLift i A := by rfl
end SubsystemLiftAndBond
end QuantumInformation
end
end
section
section
open Matrix Complex
open scoped ComplexConjugate
namespace TauCeti
def pauli : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
theorem pauli_apply (x : Fin 3 → ℝ) :
    pauli x = !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)] :=
  (rfl)
def pauliCoord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A 1 0).re, (A 1 0).im, (A 0 0).re]
  map_add' A B := by
    ext i
    fin_cases i <;> simp
  map_smul' c A := by
    ext i
    fin_cases i <;> simp
theorem pauliCoord_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliCoord A = ![(A 1 0).re, (A 1 0).im, (A 0 0).re] :=
  (rfl)
theorem isHermitian_pauli (x : Fin 3 → ℝ) : (pauli x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply, Complex.ext_iff]
@[simp]
theorem trace_pauli (x : Fin 3 → ℝ) : (pauli x).trace = 0 := by
  simp [pauli_apply, trace_fin_two]
theorem pauli_pauliCoord {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 0) : pauli (pauliCoord A) = A := by
  have h01 : A 0 1 = conj (A 1 0) := by simpa using (congrFun₂ hA 0 1).symm
  have h00 : (A 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 0 0)
    simp only [conjTranspose_apply, star_def, conj_im] at this
    linarith
  have h11 : A 1 1 = -A 0 0 := by
    rw [trace_fin_two] at htr
    linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli_apply, pauliCoord_apply, Complex.ext_iff, h01, h11, h00]
theorem pauli_mul_pauli (x y : Fin 3 → ℝ) :
    pauli x * pauli y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      I • pauli (x ⨯₃ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli_apply, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
theorem trace_pauli_mul_pauli (x y : Fin 3 → ℝ) :
    (pauli x * pauli y).trace = 2 * ((x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [pauli_mul_pauli, trace_add, trace_smul, trace_smul, trace_pauli, trace_one]
  simp [mul_comm]
end TauCeti
end
end
section
section
namespace TauCeti
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ
namespace SU2
noncomputable def torusMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(z : ℂ), ((z : ℂ))⁻¹]
@[simp]
theorem torusMatrix_one : torusMatrix 1 = 1 := by
  rw [torusMatrix, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp
@[simp]
theorem torusMatrix_mul (z w : Circle) :
    torusMatrix (z * w) = torusMatrix z * torusMatrix w := by
  rw [torusMatrix, torusMatrix, torusMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]
@[simp]
theorem star_torusMatrix (z : Circle) : star (torusMatrix z) = torusMatrix z⁻¹ := by
  have hz : star (z : ℂ) = ((z : ℂ))⁻¹ := by simpa using (Circle.coe_inv_eq_conj z).symm
  rw [Matrix.star_eq_conjTranspose, torusMatrix, torusMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp [hz]
@[simp]
theorem det_torusMatrix (z : Circle) : (torusMatrix z).det = 1 := by
  rw [torusMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]
theorem torusMatrix_mem (z : Circle) :
    torusMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, det_torusMatrix z⟩
  rw [Matrix.mem_unitaryGroup_iff, star_torusMatrix, ← torusMatrix_mul, mul_inv_cancel,
    torusMatrix_one]
noncomputable def torusHom : Circle →* SU2 where
  toFun z := ⟨torusMatrix z, torusMatrix_mem z⟩
  map_one' := Subtype.ext torusMatrix_one
  map_mul' z w := Subtype.ext (torusMatrix_mul z w)
@[simp]
theorem coe_torusHom (z : Circle) : (torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = torusMatrix z := (rfl)
noncomputable def torusExp (θ : ℝ) : SU2 := torusHom (Circle.exp θ)
@[simp]
theorem coe_torusExp (θ : ℝ) :
    (torusExp θ : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] := by
  rw [torusExp, coe_torusHom, torusMatrix]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_neg]
@[simp]
theorem torusExp_add (θ φ : ℝ) : torusExp (θ + φ) = torusExp θ * torusExp φ := by
  rw [torusExp, torusExp, torusExp, Circle.exp_add, map_mul]
@[simp]
theorem torusExp_zero : torusExp 0 = 1 := by rw [torusExp, Circle.exp_zero, map_one]
@[simp]
theorem torusExp_neg (θ : ℝ) : torusExp (-θ) = (torusExp θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← torusExp_add, neg_add_cancel, torusExp_zero])
end SU2
end TauCeti
end
end
section
namespace Papers.arxiv_2607_21798
section
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']
end Papers.arxiv_2607_21798
end
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh
end Papers.arxiv_2607_21798
end
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
lemma commutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    commutatorOp (pauliZOp i) (pauliXOp i) = ((2 : ℂ) * Complex.I) • pauliYOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliZOp_pauliXOp_same i)
    (pauliZOp_comp_pauliXOp_same i)
lemma commutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliYOp i) = ((2 : ℂ) * Complex.I) • pauliZOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliXOp_pauliYOp_same i)
    (pauliXOp_comp_pauliYOp_same i)
lemma commutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliYOp i) (pauliZOp i) = ((2 : ℂ) * Complex.I) • pauliXOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliYOp_pauliZOp_same i)
    (pauliYOp_comp_pauliZOp_same i)
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring
end QuantumInformation
end
end
section
section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators InnerProductSpace
section SiteSwap
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)
@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl
private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl
end SiteSwap
section SpinLadderAndDot
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j
@[simp, grind =] lemma pauliDotOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    pauliDotOp i j ψ =
      pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) + pauliZOp i (pauliZOp j ψ) := by rfl
private lemma bitFlip_bitFlip_eq_bitSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : Fin N → Bool} (hneq : x i ≠ x j) : bitFlip j (bitFlip i x) = bitSwap i j x := by
  ext m; by_cases hmi : m = i
  · rw [hmi]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
  · by_cases hmj : m = j
    · rw [hmj]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
    · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]
end SpinLadderAndDot
section Symmetries
noncomputable def totalSpinX (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i
lemma totalSpinX_def (N : ℕ) : totalSpinX N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i := by rfl
noncomputable def totalSpinY (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i
lemma totalSpinY_def (N : ℕ) : totalSpinY N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i := by rfl
noncomputable def totalSpinZ (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i
lemma totalSpinZ_def (N : ℕ) : totalSpinZ N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i := by rfl
private lemma commutatorOp_sum_pauli {N : ℕ} (A B C : Fin N → Module.End ℂ (QubitSpace N))
    (hsame : ∀ i, commutatorOp (A i) (B i) = ((2 : ℂ) * Complex.I) • C i)
    (hne : ∀ i j, i ≠ j → commutatorOp (A i) (B j) = 0) :
    commutatorOp ((1 / 2 : ℂ) • ∑ i : Fin N, A i) ((1 / 2 : ℂ) • ∑ j : Fin N, B j) =
      Complex.I • ((1 / 2 : ℂ) • ∑ i : Fin N, C i) := by
  apply LinearMap.ext; intro ψ
  have hsum : (∑ i : Fin N, ((∑ j : Fin N, A i (B j ψ)) - ∑ j : Fin N, B j (A i ψ))) =
      ∑ i : Fin N, ((2 : ℂ) * Complex.I) • C i ψ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simpa [commutatorOp_apply] using DFunLike.congr_fun (hsame i) ψ
    · intro j _ hji; simpa [commutatorOp_apply] using DFunLike.congr_fun (hne i j hji.symm) ψ
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [commutatorOp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [← smul_sub, ← smul_sub, smul_smul, Finset.sum_comm (f := fun x d ↦ A d (B x ψ)),
    ← Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_smul, smul_smul]; congr 1; ring
theorem commutatorOp_totalSpinX_totalSpinY (N : ℕ) :
    commutatorOp (totalSpinX N) (totalSpinY N) = Complex.I • totalSpinZ N :=
  commutatorOp_sum_pauli pauliXOp pauliYOp pauliZOp commutatorOp_pauliXOp_pauliYOp_same
    fun _ _ hij ↦ commutatorOp_pauliXOp_pauliYOp_of_ne hij
theorem commutatorOp_totalSpinY_totalSpinZ (N : ℕ) :
    commutatorOp (totalSpinY N) (totalSpinZ N) = Complex.I • totalSpinX N :=
  commutatorOp_sum_pauli pauliYOp pauliZOp pauliXOp commutatorOp_pauliYOp_pauliZOp_same
    fun _ _ hij ↦ commutatorOp_pauliYOp_pauliZOp_of_ne hij
theorem commutatorOp_totalSpinZ_totalSpinX (N : ℕ) :
    commutatorOp (totalSpinZ N) (totalSpinX N) = Complex.I • totalSpinY N :=
  commutatorOp_sum_pauli pauliZOp pauliXOp pauliYOp commutatorOp_pauliZOp_pauliXOp_same
    fun _ _ hij ↦ commutatorOp_pauliZOp_pauliXOp_of_ne hij
end Symmetries
end XXXSpinChain
end
end
section
section
open Polynomial RCLike
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]
end Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation XXXSpinChain
private theorem totalSpin_components (n : ℕ) :
    toEuclideanLin (collectiveSpin n 0) = totalSpinX n ∧
    toEuclideanLin (collectiveSpin n 1) = totalSpinY n ∧
    toEuclideanLin (collectiveSpin n 2) = totalSpinZ n := by
  simp [collectiveSpin, siteSpin, totalSpinX_def, totalSpinY_def, totalSpinZ_def,
    Finset.smul_sum, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
    toEuclideanLin_pauliSiteZ]
theorem collectiveSpin_commutators (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    X * Y - Y * X = Complex.I • Z ∧
    Y * Z - Z * Y = Complex.I • X ∧
    Z * X - X * Z = Complex.I • Y := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := totalSpin_components n
  refine ⟨toEuclideanLin.injective ?_, toEuclideanLin.injective ?_, toEuclideanLin.injective ?_⟩
  all_goals simp only [map_sub, map_smul, Matrix.toLpLin_mul_same, hx, hy, hz]
  · exact commutatorOp_totalSpinX_totalSpinY n
  · exact commutatorOp_totalSpinY_totalSpinZ n
  · exact commutatorOp_totalSpinZ_totalSpinX n
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped InnerProductSpace
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring
theorem spinSectorDimension_eq (k j : ℕ) :
    (spinSectorDimension k j : ℝ) =
      ((j : ℝ) + 1) ^ 2 / ((k : ℝ) + j + 1) * (2 * k + j).choose k := by
  have h : (spinSectorDimension k j : ℝ) * (k + j + 1 : ℝ) =
      ((j : ℝ) + 1) ^ 2 * (2 * k + j).choose k := by
    exact_mod_cast spinSectorDimension_mul k j
  have hpos : (0 : ℝ) < k + j + 1 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  exact h
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega
end
end Papers.arxiv_2607_21798
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section StarRepAndCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]
namespace IsSl2StarRep
variable {Sz Sp Sm : V →ₗ[ℂ] V}
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module
end IsSl2StarRep
end StarRepAndCasimir
section SectorAndLadder
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity
namespace IsSl2StarRep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl
private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _
private theorem coe_sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) (v : sector Sz Sp Sm twoS m₁) :
    (sectorCast (Sz := Sz) (Sp := Sp) (Sm := Sm) hm v : V) = (v : V) := by
  subst hm
  rfl
private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]
section InvariantOperator
variable {E : V →ₗ[ℂ] V}
theorem comm_casimirOp_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) :
    E ∘ₗ casimirOp Sz Sp Sm = casimirOp Sz Sp Sm ∘ₗ E := by
  ext v
  have hz := LinearMap.congr_fun hEz v
  have hzz := LinearMap.congr_fun hEz (Sz v)
  have hp := LinearMap.congr_fun hEp (Sm v)
  have hm := LinearMap.congr_fun hEm (Sp v)
  have hp' := LinearMap.congr_fun hEp v
  have hm' := LinearMap.congr_fun hEm v
  simp only [LinearMap.comp_apply] at hz hzz hp hm hp' hm' ⊢
  simp only [casimirOp_apply, map_add, map_smul, hzz, hz, hp, hm, hp', hm']
theorem mem_sector_map_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : E v ∈ sector Sz Sp Sm twoS twoM := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun (comm_casimirOp_of_comm hEz hEp hEm) v
  have hz := LinearMap.congr_fun hEz v
  simp only [LinearMap.comp_apply] at hc hz
  exact mem_sector_iff.mpr ⟨by rw [← hc, hcas, map_smul], by rw [← hz, hsz, map_smul]⟩
private theorem iterateRaiseIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    (twoS : ℕ) (twoM : ℤ) (k : ℕ) (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM + 2 * (k : ℤ) ≤ (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    E (iterateRaiseIsometry h twoS twoM k hlo hhi v : V) =
      (iterateRaiseIsometry h twoS twoM k hlo hhi
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  induction k generalizing twoM with
  | zero => simp only [iterateRaiseIsometry, coe_sectorCast]
  | succ k ih =>
      simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
      have hstep : E (h.stepRaiseIsometry twoS twoM hlo (by omega) v : V) =
          (h.stepRaiseIsometry twoS twoM hlo (by omega)
            ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
        have hp := LinearMap.congr_fun hEp v.1
        simp only [LinearMap.comp_apply] at hp
        simp only [coe_stepRaiseIsometry_apply, map_smul, hp]
      rw [ih (twoM + 2) (by omega) (by omega) _]
      congr 1
      congr 1
      exact Subtype.ext hstep
theorem ladderIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (v : sector Sz Sp Sm twoS twoM) :
    E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' v : V) =
      (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  let Φ := h.raiseToTopIsometry twoS twoM hlo hhi hpar
  let Ψ := h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar'
  have hΦ : E (Φ v : V) = (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
    simp only [Φ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM _ hlo _ v
  let w : sector Sz Sp Sm twoS twoM' := Ψ.symm (Φ v)
  have hΨ : E (Ψ w : V) = (Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ : V) := by
    simp only [Ψ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM' _ hlo' _ w
  have h_eq : Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ =
      Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ :=
    Subtype.ext (by rw [← hΨ, show Ψ w = Φ v from Ψ.apply_symm_apply (Φ v), hΦ])
  have h_symm := congrArg Ψ.symm h_eq
  rw [Ψ.symm_apply_apply] at h_symm
  change E (w : V) = (Ψ.symm (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩) : V)
  exact congrArg Subtype.val h_symm
theorem trace_restrict_sector_eq_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM)
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) =
      LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM')
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
  let Φ := (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar').toLinearEquiv
  have hconj : E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv) =
      Φ.conj (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hc := h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' (Φ.symm x)
    have hΦ : (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar') (Φ.symm x) = x :=
      Φ.apply_symm_apply x
    rw [hΦ] at hc
    simpa [Φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply] using hc
  rw [hconj, LinearMap.trace_conj']
end InvariantOperator
section FiniteDimensionalSpectrum
private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩
variable [FiniteDimensional ℂ V]
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end FiniteDimensionalSpectrum
end IsSl2StarRep
end SectorAndLadder
section SpinHalfWitness
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring
end SpinHalfWitness
end Sl2StarRep
end
end
section
section
namespace TauCeti.SU2
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]
end TauCeti.SU2
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section SpinHalfTensor
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl
end SpinHalfTensor
open TauCeti.SU2
end Sl2StarRep
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
end Papers.arxiv_2607_21798
end
end
section
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
theorem eigenspaceProj_mul_self (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * eigenspaceProj A μ = eigenspaceProj A μ := by
  rw [eigenspaceProj_def, ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
set_option maxHeartbeats 1500000 in
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  let v := hA.eigenvectorBasis i
  have he : toEuclideanLin A v = ((hA.eigenvalues i : ℝ) : 𝕜) • v := by
    ext j
    simpa [v, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  change toEuclideanLin (eigenspaceProj A μ) v = (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
  rw [eigenspaceProj_def]
  rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ he]
  by_cases h : hA.eigenvalues i = μ
  · have hv : v ∈ Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜) :=
      Module.End.mem_eigenspace_iff.mpr (h ▸ he)
    simpa [h, v] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · have hv : v ∈ (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜))ᗮ := by
      intro w hw
      exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces
        (show (μ : 𝕜) ≠ (hA.eigenvalues i : 𝕜) from fun heq ↦ h (RCLike.ofReal_injective heq.symm)) ⟨w, hw⟩ ⟨v, Module.End.mem_eigenspace_iff.mpr he⟩
    simpa [h, v] using ((Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection_apply_eq_zero_iff.mpr hv).symm
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega
noncomputable def spinAcceptance (β ω : ℝ) := min 1 (Real.exp (-β * ω))
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2
noncomputable def spinGibbsWeight (n : ℕ+) (β : ℝ) (k : SpinLevel n) : ℝ :=
  spinSectorDimension k (twiceSectorSpin n k) *
    Real.exp (-β * workingEnergy n ((twiceSectorSpin n k : ℝ) / 2))
noncomputable def spinJumpRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let proposal := if u.val = v.val + 1 then spinUpProposal u j
    else if v.val = u.val + 1 then spinDownProposal u j else 0
  proposal * spinAcceptance β
    (workingEnergy n ((twiceSectorSpin n v : ℝ) / 2) - workingEnergy n ((j : ℝ) / 2))
noncomputable def spinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β v u - if v = u then ∑ w, spinJumpRate n β w u else 0
theorem spinRate_column_sum (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ∑ v, spinRate n β v u = 0 := by
  simp [spinRate, Finset.sum_sub_distrib]
theorem spinProposal_balance (k j : ℕ) :
    (spinSectorDimension (k + 1) j : ℝ) * spinUpProposal (k + 1) j =
      (spinSectorDimension k (j + 2) : ℝ) * spinDownProposal k (j + 2) := by
  let n := 2 * (k + 1) + j
  have hn : 2 * k + (j + 2) = n := by dsimp [n]; omega
  have hk : n - k = k + j + 2 := by dsimp [n]; omega
  have h := Nat.choose_succ_right_eq n k
  rw [hk] at h
  have hr : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (k + j + 2) := by
    exact_mod_cast h
  rw [spinSectorDimension_eq, spinSectorDimension_eq, hn]
  change _ * (n.choose (k + 1) : ℝ) * _ = _
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc : (0 : ℝ) < k + j + 2 := by positivity
  calc
    _ = ((j : ℝ) + 1) * (j + 3) / 2 * ((n.choose (k + 1) : ℝ) * (k + 1) / (k + j + 2)) := by
      field_simp
      ring
    _ = _ := by
      rw [hr]
      field_simp
      ring
private theorem boltzmann_acceptance (β a b : ℝ) :
    Real.exp (-β * a) * spinAcceptance β (b - a) =
      Real.exp (-β * b) * spinAcceptance β (a - b) := by
  simp only [spinAcceptance, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  rw [show -β * a + -β * (b - a) = -β * b by ring,
    show -β * b + -β * (a - b) = -β * a by ring, min_comm]
private theorem spinJumpRate_balance_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    spinGibbsWeight n β u * spinJumpRate n β v u =
      spinGibbsWeight n β v * spinJumpRate n β u v := by
  have hv : v.val ≠ u.val + 1 := by omega
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  let a := workingEnergy n ((twiceSectorSpin n u : ℝ) / 2)
  let b := workingEnergy n ((twiceSectorSpin n v : ℝ) / 2)
  simp only [spinGibbsWeight, spinJumpRate, if_pos hu, if_neg hv]
  have hp : (spinSectorDimension u (twiceSectorSpin n u) : ℝ) *
      spinUpProposal u (twiceSectorSpin n u) =
      (spinSectorDimension v (twiceSectorSpin n v) : ℝ) *
        spinDownProposal v (twiceSectorSpin n v) :=
    by rw [hj, hu]; exact spinProposal_balance _ _
  change _ * Real.exp (-β * a) * (_ * spinAcceptance β (b - a)) =
    _ * Real.exp (-β * b) * (_ * spinAcceptance β (a - b))
  simpa only [mul_mul_mul_comm] using congrArg₂ (· * ·) hp (boltzmann_acceptance β a b)
theorem spinRate_detailed_balance (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinGibbsWeight n β u * spinRate n β v u = spinGibbsWeight n β v * spinRate n β u v := by
  by_cases heq : v = u
  · subst v; rfl
  simp only [spinRate, if_neg heq, if_neg (Ne.symm heq), sub_zero]
  by_cases hup : u.val = v.val + 1
  · exact spinJumpRate_balance_up n β v u hup
  by_cases hdown : v.val = u.val + 1
  · exact (spinJumpRate_balance_up n β u v hdown).symm
  simp [spinJumpRate, hup, hdown]
theorem workingEnergy_spin_step (n : ℕ+) (j : ℕ) :
    workingEnergy n (((j : ℝ) + 2) / 2) - workingEnergy n (j / 2) = -(j + 2) / (n : ℕ) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  rw [workingEnergy_def, workingEnergy_def]
  field_simp
  ring
theorem spinJumpRate_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hu : u.val = v.val + 1) :
    spinJumpRate n β v u = spinUpProposal u (twiceSectorSpin n u) *
      spinAcceptance β (-((twiceSectorSpin n u : ℝ) + 2) / (n : ℕ)) := by
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  simp only [spinJumpRate, if_pos hu, hj, Nat.cast_add, Nat.cast_ofNat,
    workingEnergy_spin_step]
theorem spinJumpRate_down (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hv : v.val = u.val + 1) :
    spinJumpRate n β v u = spinDownProposal u (twiceSectorSpin n u) *
      spinAcceptance β ((twiceSectorSpin n u : ℝ) / (n : ℕ)) := by
  have hu : u.val ≠ v.val + 1 := by omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  simp only [spinJumpRate, if_neg hu, if_pos hv, hj, Nat.cast_add, Nat.cast_ofNat]
  congr 2
  linear_combination -(workingEnergy_spin_step n (twiceSectorSpin n v))
theorem spinGibbsWeight_pos (n : ℕ+) (β : ℝ) (u : SpinLevel n) : 0 < spinGibbsWeight n β u :=
  mul_pos (Nat.cast_pos.mpr (spinSectorDimension_pos _ _)) (Real.exp_pos _)
noncomputable def spinProbability (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  spinGibbsWeight n β u / ∑ w, spinGibbsWeight n β w
theorem spinProbability_sum (n : ℕ+) (β : ℝ) : ∑ u, spinProbability n β u = 1 := by
  have hz : 0 < ∑ u, spinGibbsWeight n β u :=
    Finset.sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) Finset.univ_nonempty
  simp only [spinProbability, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hz.ne']
theorem spinJumpRate_nonneg (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : 0 ≤ spinJumpRate n β v u := by
  have hacc (ω : ℝ) : 0 ≤ spinAcceptance β ω := le_min zero_le_one (Real.exp_pos _).le
  apply mul_nonneg _ (hacc _)
  split_ifs with hup hdown
  · unfold spinUpProposal
    positivity
  · have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hj : 1 ≤ twiceSectorSpin n u := by omega
    have hj' : (1 : ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hj
    unfold spinDownProposal
    have := sub_nonneg.mpr hj'
    positivity
  · exact le_rfl
theorem spinRate_down_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (v u : SpinLevel n)
    (hv : v.val = u.val + 1) :
    (n : ℕ) * Real.exp (-β) / 12 ≤ spinRate n β v u := by
  have hne : v ≠ u := by intro he; subst v; omega
  rw [spinRate, if_neg hne, sub_zero, spinJumpRate_down n β v u hv]
  let j := twiceSectorSpin n u
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hjNat : 2 ≤ j := by dsimp [j]; omega
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast hjNat
  have hnr : 2 * (u.val : ℝ) + j = (n : ℕ) := by exact_mod_cast h₁
  have hnp : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : (j : ℝ) / (n : ℕ) ≤ 1 :=
    (div_le_one hnp).mpr (by linarith [show (0 : ℝ) ≤ u.val by positivity])
  have hacc : Real.exp (-β) ≤ spinAcceptance β (j / (n : ℕ)) := by
    apply le_min (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_exp.mpr _)
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hq)]
  have hfrac : (1/3 : ℝ) ≤ ((j : ℝ) - 1) / (j + 1) := by
    rw [le_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)]
    linarith
  have hprop : (n : ℕ) / 12 ≤ spinDownProposal u j := by
    unfold spinDownProposal
    calc
      ((n : ℕ) : ℝ) / 12 ≤ (1 / 3) * (u.val + (j : ℝ) + 1) / 2 := by linarith
      _ ≤ _ := by gcongr
  calc
    _ = (((n : ℕ) : ℝ) / 12) * Real.exp (-β) := by ring
    _ ≤ _ := mul_le_mul hprop hacc (Real.exp_pos _).le
      (le_trans (by positivity : (0 : ℝ) ≤ (n : ℕ) / 12) hprop)
theorem spinJumpRate_eq_zero_of_nonadjacent (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (h₁ : u.val ≠ v.val + 1) (h₂ : v.val ≠ u.val + 1) :
    spinJumpRate n β v u = 0 := by simp [spinJumpRate, h₁, h₂]
theorem spinJumpRate_le_size (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinJumpRate n β v u ≤ (n : ℝ) := by
  let j := twiceSectorSpin n u
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hcount : (2 : ℝ) * u.val + j = n := by exact_mod_cast twiceSectorSpin_add n u
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hk : (0 : ℝ) ≤ u.val := by positivity
  have hacc (ω : ℝ) : spinAcceptance β ω ≤ 1 := min_le_left ..
  by_cases h₁ : u.val = v.val + 1
  · rw [spinJumpRate_up n β v u h₁]
    have hprop : spinUpProposal u j ≤ n := by
      have hq : ((j : ℝ) + 3) / (j + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      unfold spinUpProposal
      linarith only [mul_le_mul_of_nonneg_right hq hk, hcount, hj, hk]
    exact (mul_le_of_le_one_right (by unfold spinUpProposal; positivity) (hacc _)).trans hprop
  by_cases h₂ : v.val = u.val + 1
  · rw [spinJumpRate_down n β v u h₂]
    have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hjp : 1 ≤ j := by dsimp [j]; omega
    have hpos : (0 : ℝ) ≤ j - 1 := sub_nonneg.mpr (by exact_mod_cast hjp)
    have hprop : spinDownProposal u j ≤ n := by
      have hq : ((j : ℝ) - 1) / (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      unfold spinDownProposal
      linarith only [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ u.val + j + 1),
        hcount, hk, hn]
    exact (mul_le_of_le_one_right (by unfold spinDownProposal; positivity) (hacc _)).trans hprop
  rw [spinJumpRate_eq_zero_of_nonadjacent n β v u h₁ h₂]
  positivity
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
noncomputable def spinAdjoint {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
@[simp] theorem spinAdjoint_apply {d : Type*} [Fintype d] (A X : Matrix d d ℂ) :
    spinAdjoint A X = A * X - X * A := rfl
noncomputable def observableCasimir (n : ℕ) :
    Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  ∑ a, (spinAdjoint (collectiveSpin n a)) ^ 2
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩
theorem commuting_bohr_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ) (h : Commute H A) (ω : ℝ) :
    bohrComponent H hH ω A = if ω = 0 then A else 0 := by
  classical
  have hn {ν : ℝ} (hν : ν ≠ 0) : bohrComponent H hH ν A = 0 := by
    unfold bohrComponent sectorComponent
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · change (p.1 : ℝ) - p.2 = ν at hp
      have hne : (p.1 : ℝ) ≠ p.2 := by intro he; rw [he, sub_self] at hp; exact hν hp.symm
      rw [(PaperLib.Matrix.commute_eigenspaceProj_of_commute h _).eq, mul_assoc,
        PaperLib.Matrix.spectral_projectors_orthogonal H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw
noncomputable def rotationalRankSpace (n l : ℕ) :
    Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Module.End.eigenspace (observableCasimir n) ((l : ℂ) * (l + 1))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
theorem mem_orthogonalGroup_iff_dotProduct_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} :
    A ∈ orthogonalGroup n R ↔ ∀ x y, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [mem_orthogonalGroup_iff']
  refine ⟨fun h x y => ?_, fun h => Matrix.ext fun i j => ?_⟩
  · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  · have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [mulVec_single_one, single_dotProduct, one_mul] at hij
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [dotProduct, Pi.single_apply, eq_comm] using hij
end Matrix
end
end
section
open scoped ComplexConjugate
section
open Matrix Complex
namespace TauCeti
variable (U V : Matrix.unitaryGroup (Fin 2) ℂ)
private theorem isHermitian_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_pauli x)
private theorem trace_mul_mul_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = A.trace := by
  rw [trace_mul_cycle, mem_unitaryGroup_iff'.mp U.2, one_mul]
private theorem trace_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
  rw [trace_mul_mul_star, trace_pauli]
noncomputable def pauliRotation : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (pauliCoord ∘ₗ LinearMap.mulLeft ℝ (U : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
    LinearMap.mulRight ℝ (star (U : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ pauli)
theorem pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauliRotation U *ᵥ x = pauliCoord
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [pauliRotation, LinearMap.toMatrix'_mulVec]
  simp [mul_assoc]
theorem pauli_pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauli (pauliRotation U *ᵥ x) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliRotation_mulVec]
  exact pauli_pauliCoord (isHermitian_mul_pauli_mul_star U x) (trace_mul_pauli_mul_star U x)
private theorem mul_mul_mul_star (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * star (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * B * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simpa using map_mul (Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℂ) U) A B
theorem dotProduct_pauliRotation_mulVec (x y : Fin 3 → ℝ) :
    (pauliRotation U *ᵥ x) ⬝ᵥ (pauliRotation U *ᵥ y) = x ⬝ᵥ y := by
  have h := trace_pauli_mul_pauli (pauliRotation U *ᵥ x) (pauliRotation U *ᵥ y)
  rw [pauli_pauliRotation_mulVec, pauli_pauliRotation_mulVec, ← mul_mul_mul_star,
    trace_mul_mul_star, trace_pauli_mul_pauli] at h
  simpa using h.symm
theorem pauliRotation_mem_orthogonalGroup : pauliRotation U ∈ orthogonalGroup (Fin 3) ℝ :=
  mem_orthogonalGroup_iff_dotProduct_mulVec.mpr (dotProduct_pauliRotation_mulVec U)
end TauCeti
end
end
section
section
namespace Matrix
def reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R] [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    Matrix m m A ≃⋆ₐ[R] Matrix n n A where
  __ := reindexRingEquiv A e
  __ := reindexLinearEquiv R A e e
  map_star' _ := rfl
@[simp] theorem coe_reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R]
    [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    ⇑(reindexStarAlgEquiv R A e) = reindex e e := rfl
end Matrix
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
abbrev qubitBitMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv A
noncomputable def qubitSiteEmbedding {n : ℕ} (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (subsystemLiftAlgHom (α := fun _ : Fin n ↦ Bool) i).comp
    (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toAlgHom
private theorem siteEmbedding_bitPauli {n : ℕ} (i : Fin n) (x z : Bool) :
    qubitSiteEmbedding i (pauliBitMat x z) =
      pauliNMat 0 (Function.update (fun _ ↦ false) i x)
        (Function.update (fun _ ↦ false) i z) := by
  simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
    AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
  change Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i
    (qubitBitMatrix (pauliBitMat x z)) = _
  rw [subsystemLift_eq_piKronecker_update]
  ext u v
  rw [Matrix.piKronecker_apply, pauliNMat_def, pauliPhase_zero, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne h, pauliBitMat_false_false, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
theorem sitePauli_eq_embedding {n : ℕ} (i : Fin n) (a : Fin 3) :
    sitePauli a i = qubitSiteEmbedding i (TauCeti.pauli (Pi.single a 1)) := by
  have hz : Function.update (fun _ : Fin n ↦ false) i false = (fun _ ↦ false) := by
    exact Function.update_eq_self i _
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · have e : TauCeti.pauli (Pi.single (0 : Fin 3) 1) = pauliBitMat true false := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliXMat] <;> decide
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
  · have e : TauCeti.pauli (Pi.single (1 : Fin 3) 1) = pauliBitMat true true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliYMat] <;> decide
    rw [e, siteEmbedding_bitPauli]
    rfl
  · have e : TauCeti.pauli (Pi.single (2 : Fin 3) 1) = pauliBitMat false true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliZMat, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide]
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
noncomputable def collectiveUnitary (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have e : qubitBitMatrix U.val * (qubitBitMatrix U.val)ᴴ = 1 := by
      change _ * star ((Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) U.val) = 1
      rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp U.property, map_one]
    simpa only [e] using
      (Matrix.piKronecker_one (α := fun _ : Fin n ↦ Bool) (R := ℂ))⟩
theorem collectiveUnitary_conj_embedding {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U) (qubitSiteEmbedding i A) =
      qubitSiteEmbedding i (U.val * A * U.valᴴ) := by
  simp only [Unitary.conjStarAlgAut_apply, collectiveUnitary, qubitSiteEmbedding, AlgHom.comp_apply,
    subsystemLiftAlgHom_apply, AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val) *
    Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix A) *
    (Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val))ᴴ =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix (U.val * A * U.valᴴ))
  rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    change _ * _ * star _ = (Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) (_ * _ * star _)
    rw [map_mul, map_mul, map_star]
  · simp only [Function.update_of_ne h, mul_one]
    change _ * star ((Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) U.val) = 1
    rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp U.property, map_one]
private theorem pauli_eq_sum (v : Fin 3 → ℝ) :
    TauCeti.pauli v = ∑ b, (v b : ℂ) • TauCeti.pauli (Pi.single b 1) := by
  have h : v = ∑ b, v b • Pi.single b (1 : ℝ) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [h, map_sum]
  simp only [map_smul, Complex.coe_smul]
theorem collectiveUnitary_conj_siteSpin {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (a : Fin 3) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U) (siteSpin a i) =
      ∑ b, ((TauCeti.pauliRotation U b a : ℝ) : ℂ) • siteSpin b i := by
  simp only [siteSpin, sitePauli_eq_embedding, map_smul, collectiveUnitary_conj_embedding]
  rw [← Matrix.star_eq_conjTranspose, ← TauCeti.pauli_pauliRotation_mulVec U (Pi.single a 1),
    Matrix.mulVec_single_one,
    pauli_eq_sum ((TauCeti.pauliRotation U).col a), map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul, smul_comm]
  rfl
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {R : Type*} [CommRing R]
end Matrix
end
end
section
section
namespace Matrix.specialUnitaryGroup
variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α] [StarRing α]
end Matrix.specialUnitaryGroup
end
end
section
section
namespace SU2
open Matrix Complex TauCeti TauCeti.SU2
open scoped Matrix.Norms.Operator
private lemma pauli_zero_eq : pauli (Pi.single 0 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_one_eq : pauli (Pi.single 1 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_two_eq : pauli (Pi.single 2 1) =
    Matrix.of fun | 0, 0 => (1 : ℂ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma exp_mul_I_ofReal (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  have h := Complex.exp_mul_I (x : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  linear_combination h
private lemma sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)
noncomputable def rotZ (θ : ℝ) : SU2 := torusExp (-(θ / 2))
theorem rotZ_def (θ : ℝ) : rotZ θ = torusExp (-(θ / 2)) := (rfl)
@[simp, grind =]
theorem coe_rotZ (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-((θ : ℂ) * Complex.I / 2)),
        Complex.exp ((θ : ℂ) * Complex.I / 2)] := by
  rw [rotZ_def, coe_torusExp]; congr 1; ext i; fin_cases i <;> simp <;> ring_nf
theorem coe_rotZ_eq_pauli (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli (Pi.single 2 1) := by
  have h0 : Complex.exp (-((θ : ℂ) * Complex.I / 2)) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -((θ : ℂ) * Complex.I / 2) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h1 : Complex.exp ((θ : ℂ) * Complex.I / 2) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show (θ : ℂ) * Complex.I / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal]
  rw [coe_rotZ, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
private lemma coe_rotZ_eq_of (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [coe_rotZ_eq_pauli, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)⁻¹ := by
  rw [rotZ_def, rotZ_def, neg_div, neg_neg, ← torusExp_neg, neg_neg]
private noncomputable def rotXMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
  | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotXMat_mem (θ : ℝ) : rotXMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] <;>
      first | linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq | ring
  · rw [Matrix.det_fin_two]; simp only [rotXMat, Matrix.of_apply]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
noncomputable def rotX (θ : ℝ) : SU2 := ⟨rotXMat θ, rotXMat_mem θ⟩
@[simp, grind =]
theorem coe_rotX (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
      | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
private noncomputable def rotYMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
  | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotYMat_mem (θ : ℝ) : rotYMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotYMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, Complex.conj_ofReal] <;>
      first | linear_combination hcs | ring
  · rw [Matrix.det_fin_two]; simp only [rotYMat, Matrix.of_apply]; linear_combination hcs
noncomputable def rotY (θ : ℝ) : SU2 := ⟨rotYMat θ, rotYMat_mem θ⟩
@[simp, grind =]
theorem coe_rotY (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
      | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotY_add (θ₁ θ₂ : ℝ) : rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂ := by
  apply Subtype.ext
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) = (Real.cos (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) -
      Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.cos_add] : Real.cos ((θ₁ + θ₂) / 2) = _)
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) = (Real.sin (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) +
      Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.sin_add] : Real.sin ((θ₁ + θ₂) / 2) = _)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, coe_rotY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hc, hs] <;> ring
@[simp]
theorem rotY_neg (θ : ℝ) : rotY (-θ) = (rotY θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rotY_add, neg_add_cancel, rotY_zero])
private lemma coe_rotY_pi_div_two :
    (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 1) := by
  rw [coe_rotY, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotY_neg_pi_div_two :
    (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1) := by
  rw [coe_rotY, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotZ_pi_div_two :
    (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 - Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 + Complex.I) := by
  rw [coe_rotZ_eq_of, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma coe_rotZ_neg_pi_div_two :
    (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 - Complex.I) := by
  rw [coe_rotZ_eq_of, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma su2_isUnit_coe (g : SU2) : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨(g : Matrix (Fin 2) (Fin 2) ℂ), ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ),
    by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one],
    by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]⟩, rfl⟩
private lemma su2_coe_inv_eq (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.inv_eq_right_inv (by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one])
theorem rotY_pi_div_two_conj_rotZ (θ : ℝ) :
    rotY (Real.pi / 2) * rotZ θ * (rotY (Real.pi / 2))⁻¹ = rotX θ := by
  rw [← rotY_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two,
    coe_rotZ_eq_of, coe_rotX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c] <;> ring
theorem rotZ_pi_div_two_conj_rotX (θ : ℝ) :
    rotZ (Real.pi / 2) * rotX θ * (rotZ (Real.pi / 2))⁻¹ = rotY θ := by
  rw [← rotZ_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two,
    coe_rotX, coe_rotY]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq, hI3] <;> ring
theorem coe_rotZ_eq_exp (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1)) := by
  have hsmul : (-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1) =
      Matrix.diagonal ![-((θ : ℂ) * Complex.I / 2), (θ : ℂ) * Complex.I / 2] := by
    rw [pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, Matrix.exp_diagonal, coe_rotZ]
  congr 1; ext i; fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
theorem coe_rotX_eq_exp (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 0 1)) := by
  let y := (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 0 1) = y * pauli (Pi.single 2 1) * y⁻¹ := by
    rw [show y⁻¹ = (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotY _), ← rotY_neg], show y = (rotY (Real.pi / 2) : _) from rfl,
      coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two, pauli_zero_eq, pauli_two_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] <;>
      first | linear_combination sqrt_two_sq_c / 2 | linear_combination -(sqrt_two_sq_c / 2) | ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotZ_eq_exp, su2_coe_inv_eq]
  simpa [y] using (congrArg Subtype.val (rotY_pi_div_two_conj_rotZ θ)).symm
theorem coe_rotY_eq_exp (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 1 1)) := by
  let z := (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 1 1) = z * pauli (Pi.single 0 1) * z⁻¹ := by
    rw [show z⁻¹ = (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotZ _), ← rotZ_neg], show z = (rotZ (Real.pi / 2) : _) from rfl,
      coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two, pauli_one_eq, pauli_zero_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;>
      ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotX_eq_exp, su2_coe_inv_eq]
  simpa [z] using (congrArg Subtype.val (rotZ_pi_div_two_conj_rotX θ)).symm
end SU2
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix NormedSpace QuantumInformation
noncomputable def collectiveSU2 (n : ℕ) (U : TauCeti.SU2) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  collectiveUnitary n ⟨U.val, Matrix.specialUnitaryGroup_le_unitaryGroup U.property⟩
open scoped Matrix.Norms.Operator in
private theorem collective_exp (n : ℕ) (U : TauCeti.SU2) (t : ℝ) (a : Fin 3)
    (h : U.val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1))) :
    (collectiveSU2 n U).val = exp (t • ((-Complex.I) • collectiveSpin n a)) := by
  let P := TauCeti.pauli (Pi.single a 1)
  let c : ℂ := -((t : ℂ) * Complex.I / 2)
  have hmap : qubitBitMatrix (exp (c • P)) = exp (qubitBitMatrix (c • P)) := by
    apply NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv)
    exact (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val) = _
  rw [h]
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix (exp (c • P))) = _
  simp_rw [hmap]
  rw [← Matrix.exp_multiKroneckerSum]
  congr 1
  rw [Matrix.multiKroneckerSum_def, collectiveSpin, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsite : qubitSiteEmbedding i (c • P) =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix (c • P)) := by
    simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
      AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
    rfl
  rw [← hsite]
  rw [map_smul, siteSpin, sitePauli_eq_embedding, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  dsimp [c]
  ring
noncomputable def axisRotation (a : Fin 3) (t : ℝ) : TauCeti.SU2 :=
  match a with
  | 0 => SU2.rotX t
  | 1 => SU2.rotY t
  | 2 => SU2.rotZ t
open scoped Matrix.Norms.Operator in
theorem axisRotation_exp (a : Fin 3) (t : ℝ) :
    (axisRotation a t).val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1)) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact SU2.coe_rotX_eq_exp t
  · exact SU2.coe_rotY_eq_exp t
  · exact SU2.coe_rotZ_eq_exp t
theorem collective_axis (n : ℕ) (a : Fin 3) (t : ℝ) :
    (collectiveSU2 n (axisRotation a t)).val = exp (t • ((-Complex.I) • collectiveSpin n a)) := by
  exact collective_exp n _ t a (axisRotation_exp a t)
open scoped Matrix.Norms.Operator in
private theorem commute_of_commute_exp {d : Type*} [Fintype d] [DecidableEq d]
    {A X : Matrix d d ℂ} (h : ∀ t : ℝ, Commute (exp (t • A)) X) : Commute A X := by
  have he : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
    have hd := hasDerivAt_exp_smul_const A (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at hd
    exact hd
  have hfun : (fun t : ℝ ↦ exp (t • A) * X) = fun t : ℝ ↦ X * exp (t • A) :=
    funext fun t ↦ (h t).eq
  have hl := he.mul_const X
  rw [hfun] at hl
  exact hl.unique (he.const_mul X)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem collectiveUnitary_conj_collectiveSpin (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (a : Fin 3) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U) (collectiveSpin n a) =
      ∑ b, ((TauCeti.pauliRotation U b a : ℝ) : ℂ) • collectiveSpin n b := by
  simp only [collectiveSpin, map_sum, collectiveUnitary_conj_siteSpin, Finset.smul_sum]
  rw [Finset.sum_comm]
end Papers.arxiv_2607_21798
end
end
section
open Matrix TauCeti Papers.arxiv_2607_21798
namespace PhaseDiagram.ColdHeat
private theorem rotate_quadratic {A : Type*} [Ring A] [Algebra ℂ A]
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (D : Fin 3 → A) :
    ∑ a, (∑ b, ((pauliRotation U b a : ℝ):ℂ) • D b)^2 = ∑ b, (D b)^2 := by
  classical
  let R := pauliRotation U
  have h (b c : Fin 3) : ∑ a, (R b a : ℂ)*(R c a : ℂ) = if b=c then 1 else 0 := by
    have hh := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (pauliRotation_mem_orthogonalGroup U)) b) c
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at hh
    split_ifs at hh ⊢ with e <;> exact_mod_cast hh
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  change ∑ c, ∑ a, ((R b a : ℂ)*(R c a : ℂ)) • (D c * D b) = _
  simp [← Finset.sum_smul,h,ite_smul]
theorem observableCasimir_rotation_unitary (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
    φ (observableCasimir n X) = observableCasimir n (φ X) := by
  let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
  let C := φ.toAlgEquiv.toLinearEquiv.conjAlgEquiv ℂ
  have hc (a : Fin 3) : C (spinAdjoint (collectiveSpin n a)) =
      ∑ b, ((pauliRotation U b a : ℝ):ℂ) • spinAdjoint (collectiveSpin n b) := by
    apply LinearMap.ext
    intro Y
    change φ (collectiveSpin n a * φ.symm Y - φ.symm Y * collectiveSpin n a) = _
    rw [map_sub,map_mul,map_mul,φ.apply_symm_apply]
    have ha : φ (collectiveSpin n a) = _ := collectiveUnitary_conj_collectiveSpin n U a
    rw [ha]
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,spinAdjoint_apply,smul_sub,Finset.sum_sub_distrib]
  have hall : C (observableCasimir n) = observableCasimir n := by
    simp only [observableCasimir,map_sum,map_pow,hc]
    exact rotate_quadratic U (fun a => spinAdjoint (collectiveSpin n a))
  have heq := LinearMap.congr_fun hall (φ X)
  change φ (observableCasimir n (φ.symm (φ X))) = _ at heq
  rw [φ.symm_apply_apply] at heq
  exact heq
open scoped Matrix.Norms.Operator in
theorem exp_commutator_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S X : Matrix ι ι ℂ) (c w : ℂ) (h : S*X-X*S = w • X) :
    NormedSpace.exp (c • S) * X = Complex.exp (c*w) • (X * NormedSpace.exp (c • S)) := by
  let A := c • S
  let b := c*w
  have semi : SemiconjBy X (algebraMap ℂ (Matrix ι ι ℂ) b + A) A := by
    change X * (algebraMap ℂ (Matrix ι ι ℂ) b + c • S) = (c • S) * X
    rw [mul_add,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul]
    change (c*w) • X + c • (X*S) = _
    rw [← smul_smul]
    rw [← smul_add,← h]
    abel_nf
  have he := semi.exp_right.eq
  rw [NormedSpace.exp_add_of_commute (Algebra.commutes b A),← NormedSpace.algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ,← Matrix.mul_assoc,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at he
  exact he.symm
open scoped Matrix.Norms.Operator in
theorem axial_rotation_weight (n : ℕ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (w : ℂ) (t : ℝ) (h : spinAdjoint (collectiveSpin n 2) X = w • X) :
    let U := (collectiveSU2 n (axisRotation 2 t)).val
    U * X * Uᴴ = Complex.exp (((t:ℂ)*(-Complex.I))*w) • X := by
  let U := (collectiveSU2 n (axisRotation 2 t)).val
  let c := (t:ℂ)*(-Complex.I)
  have hu : U = NormedSpace.exp (c • collectiveSpin n 2) := by
    rw [show U = _ from collective_axis n 2 t]
    congr 1
    change (t:ℂ) • ((-Complex.I) • collectiveSpin n 2) = _
    rw [smul_smul]
  have he := exp_commutator_weight (collectiveSpin n 2) X c w h
  have hv : U * X = Complex.exp (c*w) • (X*U) :=
    (congrArg (· * X) hu).trans (he.trans
      (congrArg (fun A => Complex.exp (c*w) • (X * A)) hu.symm))
  change U * X * Uᴴ = _
  rw [hv,Matrix.smul_mul,Matrix.mul_assoc]
  have hU : U * Uᴴ = 1 := (collectiveSU2 n (axisRotation 2 t)).property.2
  rw [hU,Matrix.mul_one]
end PhaseDiagram.ColdHeat
end
section
open MeasureTheory AddCircle
open scoped ComplexConjugate
namespace PhaseDiagram.ColdHeat
variable {T : ℝ} [Fact (0 < T)]
noncomputable def axialKernel (ℓ : ℕ) : C(AddCircle T, ℂ) :=
  (1/2 : ℂ) • (fourier (2*(ℓ:ℤ)) + fourier (-(2*(ℓ:ℤ))) -
    fourier (2*((ℓ:ℤ)+1)) - fourier (-(2*((ℓ:ℤ)+1))))
noncomputable def axialMoment (ℓ : ℕ) (q : ℤ) : ℂ :=
  (1/2 : ℂ) * ((if q = 2*(ℓ:ℤ) then 1 else 0) + (if q = -(2*(ℓ:ℤ)) then 1 else 0) -
    (if q = 2*((ℓ:ℤ)+1) then 1 else 0) - (if q = -(2*((ℓ:ℤ)+1)) then 1 else 0))
omit [Fact (0 < T)] in
theorem conj_axialKernel (ℓ : ℕ) (x : AddCircle T) : conj (axialKernel ℓ x) = axialKernel ℓ x := by
  simp only [axialKernel,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
    ContinuousMap.add_apply,map_mul,map_div₀,map_one,map_ofNat,map_sub,map_add,← fourier_neg,neg_neg]
  ring
set_option backward.isDefEq.respectTransparency false in
private theorem axialKernel_test (ℓ : ℕ) (f : C(AddCircle T, ℂ)) :
    (∫ x, axialKernel ℓ x * f x ∂haarAddCircle) =
    (1/2 : ℂ) * ((∫ x, fourier (2*(ℓ:ℤ)) x * f x ∂haarAddCircle) +
      (∫ x, fourier (-(2*(ℓ:ℤ))) x * f x ∂haarAddCircle) -
      (∫ x, fourier (2*((ℓ:ℤ)+1)) x * f x ∂haarAddCircle) -
      (∫ x, fourier (-(2*((ℓ:ℤ)+1))) x * f x ∂haarAddCircle)) := by
  have h (q : ℤ) : Integrable (fun x : AddCircle T => fourier q x * f x) haarAddCircle :=
    ((fourier q).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [axialKernel,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
    ContinuousMap.add_apply,mul_assoc,sub_mul,add_mul]
  let u := (2*(ℓ:ℤ))
  let v := (2*((ℓ:ℤ)+1))
  let F (q : ℤ) := fun x : AddCircle T => fourier q x * f x
  have hsub := integral_sub (f := fun x => F u x + F (-u) x - F v x) (g := F (-v))
    (((h u).add (h (-u))).sub (h v)) (h (-v))
  have hsub' := integral_sub (f := fun x => F u x + F (-u) x) (g := F v)
    ((h u).add (h (-u))) (h v)
  have hadd := integral_add (f := F u) (g := F (-u)) (h u) (h (-u))
  rw [integral_const_mul]
  exact congrArg ((1/2:ℂ) * ·) (hsub.trans (by rw [hsub',hadd]))
private theorem axial_fourier_integral (p q : ℤ) :
    (∫ x : AddCircle T, fourier p x * fourier q x ∂haarAddCircle) =
      if q = -p then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=T) q) (-p)
  simpa only [fourierCoeff,neg_neg,smul_eq_mul,Pi.single_apply,eq_comm] using h
theorem axialKernel_moment (ℓ : ℕ) (q : ℤ) :
    (∫ x : AddCircle T, axialKernel ℓ x * fourier q x ∂haarAddCircle) = axialMoment ℓ q := by
  rw [axialKernel_test]
  simp only [axial_fourier_integral,neg_neg,axialMoment]
  ring
theorem axialKernel_norm_sq_integral (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (∫ x : AddCircle T, ‖axialKernel ℓ x‖^2 ∂haarAddCircle) = 1 := by
  have h (q : ℤ) : (∫ x : AddCircle T, fourier q x * axialKernel ℓ x ∂haarAddCircle) = axialMoment ℓ q :=
    by simpa only [mul_comm] using axialKernel_moment (T:=T) ℓ q
  have point (x : AddCircle T) : ((‖axialKernel ℓ x‖^2 : ℝ) : ℂ) = axialKernel ℓ x * axialKernel ℓ x := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,conj_axialKernel]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp_rw [point]
  rw [axialKernel_test,h,h,h,h]
  simp only [axialMoment,ite_true,eq_self]
  repeat' first | (exfalso; omega) | split
  all_goals norm_num at *
private theorem sum_magnetic_hit (j : ℕ) (m : ℤ) :
    (∑ k ∈ Finset.range (2*j+1), if 2*(k:ℤ)-2*j = 2*m then (1:ℂ) else 0) =
      if -(j:ℤ) ≤ m ∧ m ≤ j then 1 else 0 := by
  by_cases hm : -(j:ℤ) ≤ m ∧ m ≤ j
  · let b := (m+j).toNat
    have hb : (b:ℤ) = m+j := Int.toNat_of_nonneg (by omega)
    have mem : b ∈ Finset.range (2*j+1) := by apply Finset.mem_range.mpr; omega
    calc
      _ = ∑ k ∈ Finset.range (2*j+1), if k = b then (1:ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> first | rfl | omega
      _ = _ := by simp [mem,hm]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [if_neg (by omega)]
theorem sum_axialMoment (ℓ j : ℕ) :
    (∑ k ∈ Finset.range (2*j+1), axialMoment ℓ (2*(k:ℤ)-2*j)) = if ℓ = j then 1 else 0 := by
  simp only [axialMoment,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp_rw [← mul_neg, sum_magnetic_hit]
  split_ifs <;> first | (exfalso; omega) | ring
end PhaseDiagram.ColdHeat
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped InnerProductSpace
private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]
private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep QuantumInformation
open scoped InnerProductSpace ComplexConjugate ComplexOrder
private theorem Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator {d : Type*} [Fintype d]
    (A B : Matrix d d ℂ) :
    spinAdjoint A ∘ₗ spinAdjoint B - spinAdjoint B ∘ₗ spinAdjoint A =
      spinAdjoint (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, spinAdjoint_apply]
  noncomm_ring
private theorem Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul {d : Type*} [Fintype d] (c : ℂ) (A : Matrix d d ℂ) :
    spinAdjoint (c • A) = c • spinAdjoint A := by
  ext1 X
  simp only [LinearMap.smul_apply, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private theorem Papers_arxiv_2607_21798_AdjointSpin_cartesian_starRep (X Y Z : Module.End ℂ E)
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hz : Z.IsSymmetric)
    (hxy : X ∘ₗ Y - Y ∘ₗ X = Complex.I • Z)
    (hyz : Y ∘ₗ Z - Z ∘ₗ Y = Complex.I • X)
    (hzx : Z ∘ₗ X - X ∘ₗ Z = Complex.I • Y) :
    IsSl2StarRep Z (X + Complex.I • Y) (X - Complex.I • Y) where
  sz_isSymmetric := hz
  sp_adjoint_sm u v := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, inner_sub_right, inner_smul_right, Complex.conj_I, hx u v, hy u v]
    ring
  comm_sp_sm := by
    calc
      _ = (-2 * Complex.I) • (X ∘ₗ Y - Y ∘ₗ X) := by
        simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
          LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hxy, smul_smul]; simp [mul_assoc]
  comm_sz_sp := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) - Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
  comm_sz_sm := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) + Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
private theorem Papers_arxiv_2607_21798_AdjointSpin_cartesian_casimir (X Y Z : Module.End ℂ E) :
    casimirOp Z (X + Complex.I • Y) (X - Complex.I • Y) = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  rw [casimirOp_def]
  simp only [sq, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
  match_scalars <;> ring_nf
  simp
end
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := spinAdjoint (collectiveSpin n a)
theorem observableSl2StarRep (n : ℕ) :
    IsSl2StarRep (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) := by
  let J := fun a ↦ spinAdjoint (collectiveSpin n a)
  have sym (a) : (J a).IsSymmetric := by
    intro A B
    change (B * 1 * (spinAdjoint (collectiveSpin n a) A)ᴴ).trace =
      (spinAdjoint (collectiveSpin n a) B * 1 * Aᴴ).trace
    simp only [spinAdjoint_apply, mul_one, conjTranspose_sub, conjTranspose_mul,
      (collectiveSpin_isHermitian n a).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [← Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  exact Papers_arxiv_2607_21798_AdjointSpin_cartesian_starRep (J 0) (J 1) (J 2) (sym 0) (sym 1) (sym 2)
    (by dsimp only [J]; rw [Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator, hxy, Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul])
    (by dsimp only [J]; rw [Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator, hyz, Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul])
    (by dsimp only [J]; rw [Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator, hzx, Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul])
theorem adjoint_ladder_casimir (n : ℕ) :
    casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) = observableCasimir n := by
  rw [Papers_arxiv_2607_21798_AdjointSpin_cartesian_casimir, observableCasimir, Fin.sum_univ_three]
end Papers.arxiv_2607_21798
end
end
section
open Matrix TauCeti Sl2StarRep Papers.arxiv_2607_21798
open scoped Matrix.Norms.Operator
namespace PhaseDiagram.ColdHeat
noncomputable def axialRotation (t : AddCircle (1 : ℝ)) : Matrix.unitaryGroup (Fin 2) ℂ :=
  let g := SU2.torusHom (AddCircle.toCircle t)
  ⟨g.val, Matrix.specialUnitaryGroup_le_unitaryGroup g.property⟩
theorem axialRotation_continuous : Continuous axialRotation := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [SU2.coe_torusHom,SU2.torusMatrix] <;>
    fun_prop (disch := first | exact Circle.coe_ne_zero _ | simp)
noncomputable abbrev axialMagneticSpace (n : ℕ) (d : ℕ) (q : ℤ) :=
  sector (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
    (adjointAxis n 0 - Complex.I • adjointAxis n 1) d q
theorem axialRotation_magnetic (n d : ℕ) (q : ℤ) (t : AddCircle (1 : ℝ))
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hX : X ∈ axialMagneticSpace n d q) :
    (collectiveUnitary n (axialRotation t)).val * X * (collectiveUnitary n (axialRotation t)).valᴴ =
      fourier q t • X := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
  let θ : ℝ := 2*Real.pi*r
  have hg : axisRotation 2 (-2*θ) = SU2.torusExp θ := by
    change _root_.SU2.rotZ (-2*θ) = _
    rw [_root_.SU2.rotZ_def]
    congr 1
    ring
  have ht : AddCircle.toCircle (r : AddCircle (1:ℝ)) = Circle.exp θ := by
    rw [AddCircle.toCircle_apply_mk,div_one]
  have he := axial_rotation_weight n X _ (-2*θ) (mem_sector_iff.mp hX).2
  dsimp only at he
  rw [hg] at he
  change (collectiveSU2 n (SU2.torusHom (AddCircle.toCircle (r:AddCircle (1:ℝ))))).val * X *
    (collectiveSU2 n (SU2.torusHom (AddCircle.toCircle (r:AddCircle (1:ℝ))))).valᴴ = _
  rw [ht,show SU2.torusHom (Circle.exp θ) = SU2.torusExp θ from rfl,he,fourier_coe_apply]
  congr 2
  rw [szEigenvalue_def]
  dsimp [θ]
  push_cast
  ring
end PhaseDiagram.ColdHeat
end
section
open Matrix TauCeti Sl2StarRep Papers.arxiv_2607_21798
namespace PhaseDiagram.ColdHeat
noncomputable abbrev physicalAngularSector (n j : ℕ) :=
  casimirSector (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
    (adjointAxis n 0 - Complex.I • adjointAxis n 1) (2*j)
theorem physicalAngularSector_eq (n j : ℕ) :
    physicalAngularSector n j = rotationalRankSpace n j := by
  ext X
  simp only [physicalAngularSector,mem_casimirSector_iff,adjoint_ladder_casimir,rotationalRankSpace,
    Module.End.mem_eigenspace_iff,casimirEigenvalue_def]
  rw [show ((2*j:ℕ):ℂ)/2 = j by push_cast; ring]
theorem physicalAngularSector_rotates (n j : ℕ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hx : X ∈ physicalAngularSector n j) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n g) X ∈ physicalAngularSector n j := by
  rw [physicalAngularSector_eq] at hx ⊢
  let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n g)
  have hv := Module.End.mem_eigenspace_iff.mp hx
  apply Module.End.mem_eigenspace_iff.mpr
  rw [← observableCasimir_rotation_unitary n g X,hv,map_smul]
theorem physical_component_of_selection {n : ℕ} (j : Fin (n+1))
    (P : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hP : ∀ k : Fin (n+1), ∀ X ∈ physicalAngularSector n k.val,
      P X = if j.val=k.val then X else 0)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : Fin (n+1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hX : (∑ k,p k) = X) (hp : ∀ k, p k ∈ rotationalRankSpace n k.val) : P X = p j := by
  rw [← hX,map_sum]
  have he (k) := hP k (p k) (by rw [physicalAngularSector_eq]; exact hp k)
  rw [Finset.sum_eq_single j]
  · rw [he j,if_pos rfl]
  · intro b _ hb
    rw [he b,if_neg (fun e => hb (Fin.ext e.symm))]
  · simp
end PhaseDiagram.ColdHeat
end
section
open MeasureTheory Set Metric
namespace PhaseDiagram.ColdHeat
theorem compact_qubitUnitary : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) := by
  apply isCompact_iff_compactSpace.mp
  exact ((isCompact_closedBall (0 : ℂ) 1).matrix).of_isClosed_subset isClosed_unitary
    fun _ hA _ _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hA _ _)
attribute [local instance] compact_qubitUnitary
noncomputable local instance : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
local instance : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
noncomputable def qubitUnitaryHaar : Measure (Matrix.unitaryGroup (Fin 2) ℂ) :=
  Measure.haarMeasure ⊤
deriving Measure.IsHaarMeasure
instance : IsProbabilityMeasure qubitUnitaryHaar :=
  ⟨Measure.haarMeasure_self⟩
end PhaseDiagram.ColdHeat
end
section
open MeasureTheory
namespace PhaseDiagram.ColdHeat
abbrev QubitUnitary := Matrix.unitaryGroup (Fin 2) ℂ
attribute [local instance] compact_qubitUnitary
noncomputable local instance : MeasurableSpace QubitUnitary := borel _
local instance : BorelSpace QubitUnitary := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
noncomputable def qubitOperatorTwirl (ρ : QubitUnitary →* (V →L[ℂ] V)) (A : V →L[ℂ] V) : V →L[ℂ] V :=
  ∫ g, ρ g * A * ρ g⁻¹ ∂qubitUnitaryHaar
omit [FiniteDimensional ℂ V] in
theorem qubitTwirl_integrable (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ) (A : V →L[ℂ] V) :
    Integrable (fun g => ρ g * A * ρ g⁻¹) qubitUnitaryHaar :=
  ((hρ.mul continuous_const).mul (hρ.comp continuous_inv)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
omit [FiniteDimensional ℂ V] in
theorem qubitOperatorTwirl_apply (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (A : V →L[ℂ] V) (v : V) : qubitOperatorTwirl ρ A v =
      ∫ g, ρ g (A (ρ g⁻¹ v)) ∂qubitUnitaryHaar :=
  ContinuousLinearMap.integral_apply (qubitTwirl_integrable ρ hρ A) v
theorem qubitOperatorTwirl_commute (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (A : V →L[ℂ] V) (h : QubitUnitary) : Commute (ρ h) (qubitOperatorTwirl ρ A) := by
  let := FiniteDimensional.complete ℂ V
  let D := V →L[ℂ] V
  let F := fun g : QubitUnitary => ρ g * A * ρ g⁻¹
  let C : D →L[ℂ] D := ((LinearMap.mulRight ℂ (ρ h⁻¹)).comp (LinearMap.mulLeft ℂ (ρ h))).toContinuousLinearMap
  have hi := qubitTwirl_integrable ρ hρ A
  have shift (g : QubitUnitary) : C (F g) = F (h*g) := by
    change ρ h * (ρ g * A * ρ g⁻¹) * ρ h⁻¹ = ρ (h*g) * A * ρ (h*g)⁻¹
    simp only [map_mul,mul_inv_rev,mul_assoc]
  have fixed : ρ h * qubitOperatorTwirl ρ A * ρ h⁻¹ = qubitOperatorTwirl ρ A := calc
    _ = ∫ g, C (F g) ∂qubitUnitaryHaar := (C.integral_comp_comm hi).symm
    _ = ∫ g, F (h*g) ∂qubitUnitaryHaar := integral_congr_ae (Filter.Eventually.of_forall shift)
    _ = _ := integral_mul_left_eq_self F h
  have cancel : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  change ρ h * qubitOperatorTwirl ρ A = qubitOperatorTwirl ρ A * ρ h
  simpa only [mul_assoc,cancel,mul_one] using congrArg (· * ρ h) fixed
theorem qubitOperatorTwirl_trace_test (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (A E : V →L[ℂ] V) (hE : ∀ g, Commute E (ρ g)) :
    LinearMap.trace ℂ V (E * qubitOperatorTwirl ρ A).toLinearMap =
      LinearMap.trace ℂ V (E*A).toLinearMap := by
  let := FiniteDimensional.complete ℂ V
  let C : (V →L[ℂ] V) →L[ℂ] ℂ := ((LinearMap.trace ℂ V).comp
    ((ContinuousLinearMap.coeLM ℂ).comp (LinearMap.mulLeft ℂ E))).toContinuousLinearMap
  have val (g : QubitUnitary) : C (ρ g*A*ρ g⁻¹) = LinearMap.trace ℂ V (E*A).toLinearMap := by
    change LinearMap.trace ℂ V (E.toLinearMap * ((ρ g).toLinearMap * A.toLinearMap * (ρ g⁻¹).toLinearMap)) = _
    have comm : E.toLinearMap*(ρ g).toLinearMap = (ρ g).toLinearMap*E.toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap (hE g).eq
    have cancel : (ρ g⁻¹).toLinearMap*(ρ g).toLinearMap = 1 := by
      have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
      exact congrArg ContinuousLinearMap.toLinearMap h
    rw [← mul_assoc,← mul_assoc,comm,mul_assoc (ρ g).toLinearMap,LinearMap.trace_mul_cycle,cancel,one_mul]
    rfl
  change C (∫ g, ρ g*A*ρ g⁻¹ ∂qubitUnitaryHaar) = _
  rw [← C.integral_comp_comm (qubitTwirl_integrable ρ hρ A)]
  simp_rw [val]
  simp
theorem qubitOperatorTwirl_intertwine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : QubitUnitary →* (V →L[ℂ] V)) (σ : QubitUnitary →* (W →L[ℂ] W))
    (hρ : Continuous ρ) (hσ : Continuous σ) (I : V →L[ℂ] W)
    (hI : ∀ g v, I (ρ g v) = σ g (I v)) (A : V →L[ℂ] V) (B : W →L[ℂ] W)
    (hAB : ∀ v, I (A v) = B (I v)) (v : V) :
    I (qubitOperatorTwirl ρ A v) = qubitOperatorTwirl σ B (I v) := by
  let := FiniteDimensional.complete ℂ V
  let := FiniteDimensional.complete ℂ W
  rw [qubitOperatorTwirl_apply ρ hρ,qubitOperatorTwirl_apply σ hσ]
  have ci : Continuous (fun g : QubitUnitary => ρ g (A (ρ g⁻¹ v))) :=
    hρ.clm_apply (A.continuous.comp ((hρ.comp continuous_inv).clm_apply continuous_const))
  rw [← I.integral_comp_comm (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun g => by dsimp only; rw [hI,hAB,hI]))
end PhaseDiagram.ColdHeat
end
section
open MeasureTheory AddCircle
namespace PhaseDiagram.ColdHeat
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
noncomputable def axialFourierOperator (ρ : QubitUnitary →* (V →L[ℂ] V))
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) : V →L[ℂ] V :=
  ∫ t, axialKernel ℓ t • ρ (tor t) ∂haarAddCircle
omit [FiniteDimensional ℂ V] in
theorem axialFourierOperator_apply (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) (v : V) :
    axialFourierOperator ρ tor ℓ v = ∫ t, axialKernel ℓ t • ρ (tor t) v ∂haarAddCircle := by
  apply ContinuousLinearMap.integral_apply
  exact ((axialKernel ℓ).continuous.smul (hρ.comp tor.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem axialFourierOperator_weight (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) (q : ℤ) (v : V)
    (hv : ∀ t, ρ (tor t) v = fourier q t • v) :
    axialFourierOperator ρ tor ℓ v = axialMoment ℓ q • v := by
  let := FiniteDimensional.complete ℂ V
  rw [axialFourierOperator_apply ρ hρ]
  simp_rw [hv,smul_smul]
  rw [integral_smul_const,axialKernel_moment]
noncomputable def axialRankOperator (ρ : QubitUnitary →* (V →L[ℂ] V))
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) : V →L[ℂ] V :=
  ((2*ℓ+1:ℕ):ℂ) • qubitOperatorTwirl ρ (axialFourierOperator ρ tor ℓ)
theorem axialRankOperator_commute (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) (g : QubitUnitary) :
    Commute (ρ g) (axialRankOperator ρ tor ℓ) :=
  (qubitOperatorTwirl_commute ρ hρ _ g).smul_right _
theorem axialFourierOperator_intertwine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : QubitUnitary →* (V →L[ℂ] V)) (σ : QubitUnitary →* (W →L[ℂ] W))
    (hρ : Continuous ρ) (hσ : Continuous σ) (I : V →L[ℂ] W)
    (hI : ∀ g v, I (ρ g v) = σ g (I v)) (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) (v : V) :
    I (axialFourierOperator ρ tor ℓ v) = axialFourierOperator σ tor ℓ (I v) := by
  let := FiniteDimensional.complete ℂ V
  let := FiniteDimensional.complete ℂ W
  rw [axialFourierOperator_apply ρ hρ,axialFourierOperator_apply σ hσ]
  have ci : Continuous (fun t : AddCircle (1:ℝ) => axialKernel ℓ t • ρ (tor t) v) := (axialKernel (T:=1) ℓ).continuous.smul ((hρ.comp tor.continuous).clm_apply (continuous_const (y:=v)))
  rw [← I.integral_comp_comm (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ:=haarAddCircle))]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun t => by dsimp only; rw [map_smul,hI]))
theorem axialRankOperator_intertwine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : QubitUnitary →* (V →L[ℂ] V)) (σ : QubitUnitary →* (W →L[ℂ] W))
    (hρ : Continuous ρ) (hσ : Continuous σ) (I : V →L[ℂ] W)
    (hI : ∀ g v, I (ρ g v) = σ g (I v)) (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) (v : V) :
    I (axialRankOperator ρ tor ℓ v) = axialRankOperator σ tor ℓ (I v) := by
  simp only [axialRankOperator,_root_.smul_apply,map_smul]
  apply congrArg (_ • ·)
  exact qubitOperatorTwirl_intertwine ρ σ hρ hσ I hI _ _
    (axialFourierOperator_intertwine ρ σ hρ hσ I hI tor ℓ) v
end PhaseDiagram.ColdHeat
end
section
namespace PhaseDiagram.ColdHeat
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {G : Type*} [Monoid G]
noncomputable def restrictRotation (ρ : G →* (V →L[ℂ] V)) (W : Submodule ℂ V)
    (hw : ∀ g x, x ∈ W → ρ g x ∈ W) : G →* (W →L[ℂ] W) where
  toFun g := ((ρ g).toLinearMap.restrict (hw g)).toContinuousLinearMap
  map_one' := by
    ext x
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul]
    rfl
theorem continuous_restrictRotation [TopologicalSpace G] (ρ : G →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (W : Submodule ℂ V) (hw : ∀ g x, x ∈ W → ρ g x ∈ W) :
    Continuous (restrictRotation ρ W hw) := by
  apply continuous_clm_apply.mpr
  intro x
  exact ((continuous_clm_apply.mp hρ) x.val).subtype_mk _
theorem restrictRotation_commute (ρ : G →* (V →L[ℂ] V)) (W : Submodule ℂ V)
    (hw : ∀ g x, x ∈ W → ρ g x ∈ W) (E : Module.End ℂ V) (hE : ∀ x ∈ W, E x ∈ W)
    (hcomm : ∀ g x, E (ρ g x) = ρ g (E x)) (g : G) :
    Commute (E.restrict hE).toContinuousLinearMap (restrictRotation ρ W hw g) := by
  apply ContinuousLinearMap.ext
  intro x
  exact Subtype.ext (hcomm g x.val)
end PhaseDiagram.ColdHeat
end
section
namespace PhaseDiagram.ColdHeat
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
theorem restricted_axial_trace (ρ : QubitUnitary →* (V →L[ℂ] V)) (hρ : Continuous ρ)
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (ℓ : ℕ) (W : Submodule ℂ V)
    (hw : ∀ g x, x ∈ W → ρ g x ∈ W)
    (hA : ∀ x ∈ W, axialRankOperator ρ tor ℓ x ∈ W)
    (hL : ∀ x ∈ W, axialFourierOperator ρ tor ℓ x ∈ W)
    (E : Module.End ℂ V) (hE : ∀ x ∈ W, E x ∈ W)
    (hcomm : ∀ g x, E (ρ g x) = ρ g (E x)) :
    LinearMap.trace ℂ W ((E.restrict hE) ∘ₗ (axialRankOperator ρ tor ℓ).toLinearMap.restrict hA) =
      ((2*ℓ+1:ℕ):ℂ) * LinearMap.trace ℂ W
        ((E.restrict hE) ∘ₗ (axialFourierOperator ρ tor ℓ).toLinearMap.restrict hL) := by
  let σ := restrictRotation ρ W hw
  have hσ : Continuous σ := continuous_restrictRotation ρ hρ W hw
  have hi (g : QubitUnitary) (v : W) : W.subtypeL (σ g v) = ρ g (W.subtypeL v) := rfl
  have ha : (axialRankOperator ρ tor ℓ).toLinearMap.restrict hA =
      (axialRankOperator σ tor ℓ).toLinearMap := by
    ext x
    exact (axialRankOperator_intertwine σ ρ hσ hρ W.subtypeL hi tor ℓ x).symm
  have hl : (axialFourierOperator ρ tor ℓ).toLinearMap.restrict hL =
      (axialFourierOperator σ tor ℓ).toLinearMap := by
    ext x
    exact (axialFourierOperator_intertwine σ ρ hσ hρ W.subtypeL hi tor ℓ x).symm
  let T := (E.restrict hE).toContinuousLinearMap
  have ht := qubitOperatorTwirl_trace_test σ hσ (axialFourierOperator σ tor ℓ) T
    (restrictRotation_commute ρ W hw E hE hcomm)
  rw [ha,hl]
  change LinearMap.trace ℂ W (T.toLinearMap ∘ₗ
    (((2*ℓ+1:ℕ):ℂ) • (qubitOperatorTwirl σ (axialFourierOperator σ tor ℓ)).toLinearMap)) = _
  rw [LinearMap.comp_smul,map_smul,smul_eq_mul]
  exact congrArg (((2*ℓ+1:ℕ):ℂ) * ·) ht
end PhaseDiagram.ColdHeat
end
section
end
section
open Matrix WildeQIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PhaseDiagram.ColdHeat
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem traceNorm_add_le (A B : Matrix ι ι ℂ) :
    traceNorm (A+B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨W,hW,hw⟩ := (BenyOreshkov.AQEC.traceNorm_dual (A+B)).1.1
  rw [hw,Matrix.add_mul,Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((BenyOreshkov.AQEC.traceNorm_dual A).1.2 ⟨W,hW,rfl⟩)
    ((BenyOreshkov.AQEC.traceNorm_dual B).1.2 ⟨W,hW,rfl⟩))
theorem traceNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  change (CFC.abs (c • A)).trace.re = ‖c‖ * (CFC.abs A).trace.re
  rw [CFC.abs_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]
  simp
theorem traceNorm_unitary_mul (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    traceNorm ((U : Matrix ι ι ℂ)*A) = traceNorm A := by
  have hU : (U : Matrix ι ι ℂ)ᴴ*(U : Matrix ι ι ℂ) = 1 := U.property.1
  change (CFC.sqrt (((U : Matrix ι ι ℂ)*A)ᴴ * ((U : Matrix ι ι ℂ)*A))).trace.re = _
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ,
    hU,one_mul]
  rfl
theorem traceNorm_mul_unitary (A : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    traceNorm (A*(U : Matrix ι ι ℂ)) = traceNorm A := by
  apply le_antisymm
  · obtain ⟨W,hW,hw⟩ := (BenyOreshkov.AQEC.traceNorm_dual (A*(U : Matrix ι ι ℂ))).1.1
    rw [hw,Matrix.mul_assoc]
    exact (BenyOreshkov.AQEC.traceNorm_dual A).1.2 ⟨_,mul_mem U.property hW,rfl⟩
  · obtain ⟨W,hW,hw⟩ := (BenyOreshkov.AQEC.traceNorm_dual A).1.1
    rw [hw]
    have hUU : (U : Matrix ι ι ℂ)*(U : Matrix ι ι ℂ)ᴴ = 1 := U.property.2
    have hv : (U : Matrix ι ι ℂ)ᴴ ∈ Matrix.unitaryGroup ι ℂ := (star U).property
    have h := (BenyOreshkov.AQEC.traceNorm_dual (A*(U : Matrix ι ι ℂ))).1.2
      ⟨(U : Matrix ι ι ℂ)ᴴ*W,mul_mem hv hW,rfl⟩
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (U : Matrix ι ι ℂ),hUU,one_mul] at h
    exact h
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 WildeQIT
open scoped Matrix.Norms.L2Operator
namespace PhaseDiagram.ColdHeat
theorem collectiveUnitary_mul (n : ℕ) (g h : QubitUnitary) :
    collectiveUnitary n (g*h) = collectiveUnitary n g * collectiveUnitary n h := by
  apply Subtype.ext
  change Matrix.piKronecker (fun _ : Fin n => qubitBitMatrix (g.val*h.val)) =
    Matrix.piKronecker (fun _ : Fin n => qubitBitMatrix g.val) *
    Matrix.piKronecker (fun _ : Fin n => qubitBitMatrix h.val)
  simp only [Matrix.piKronecker_mul,qubitBitMatrix,map_mul]
theorem continuous_collectiveUnitary_val (n : ℕ) :
    Continuous (fun g : QubitUnitary => (collectiveUnitary n g).val) := by
  apply continuous_matrix
  intro σ τ
  change Continuous (fun g : QubitUnitary => Matrix.piKronecker (fun _ : Fin n => qubitBitMatrix g.val) σ τ)
  simp only [Matrix.piKronecker_apply]
  apply continuous_finsetProd
  intro i _
  change Continuous (fun g : QubitUnitary => g.val (finTwoEquiv.symm (σ i)) (finTwoEquiv.symm (τ i)))
  exact continuous_subtype_val.matrix_elem _ _
noncomputable def qubitAdjoint (n : ℕ) : QubitUnitary →* (Op n →L[ℂ] Op n) where
  toFun g := (Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n g)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  map_one' := by
    have u : collectiveUnitary n 1 = 1 := by
      apply mul_left_cancel (a:=collectiveUnitary n 1)
      rw [← collectiveUnitary_mul,one_mul,mul_one]
    ext1 X
    change (collectiveUnitary n 1).val * X * (collectiveUnitary n 1).valᴴ = X
    simp [u]
  map_mul' := by
    intro g h
    ext1 X
    change (collectiveUnitary n (g*h)).val * X * (collectiveUnitary n (g*h)).valᴴ = _
    rw [collectiveUnitary_mul]
    change ((collectiveUnitary n g).val*(collectiveUnitary n h).val)*X*
      ((collectiveUnitary n g).val*(collectiveUnitary n h).val)ᴴ =
      (collectiveUnitary n g).val * ((collectiveUnitary n h).val * X * (collectiveUnitary n h).valᴴ) * (collectiveUnitary n g).valᴴ
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
theorem qubitAdjoint_apply (n : ℕ) (g : QubitUnitary) (X : Op n) :
    qubitAdjoint n g X = (collectiveUnitary n g).val * X * (collectiveUnitary n g).valᴴ := rfl
theorem continuous_qubitAdjoint (n : ℕ) : Continuous (qubitAdjoint n) :=
  continuous_clm_apply.mpr fun _ =>
    ((continuous_collectiveUnitary_val n).mul continuous_const).mul (continuous_collectiveUnitary_val n).star
theorem traceNorm_qubitAdjoint (n : ℕ) (g : QubitUnitary) (X : Op n) :
    traceNorm (qubitAdjoint n g X) = traceNorm X := by
  let U := collectiveUnitary n g
  change traceNorm ((U.val*X)*((star U : Matrix.unitaryGroup _ ℂ) : Op n)) = _
  rw [traceNorm_mul_unitary,traceNorm_unitary_mul]
end PhaseDiagram.ColdHeat
end
section
open MeasureTheory
namespace PhaseDiagram.ColdHeat
theorem hasSum_spin_dimension {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => (1/2 : ℝ) * (2 * (k + 1 : ℝ) + 1) * x^(k+1))
      (x * (3 - x) / (2 * (1 - x)^2)) := by
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs,abs_of_nonneg hx] using hx1 : ‖x‖ < 1)
  have h₀ := hasSum_geometric_of_lt_one hx hx1
  convert! (h₁.mul_left x).add (h₀.mul_left (3*x/2)) using 1
  · ext k
    simp only [pow_succ]
    ring
  · field_simp [sub_ne_zero.mpr hx1.ne']
    ring
theorem spin_dimension_bound {x : ℝ} (hx : 0 ≤ x) (hxe : x ≤ Real.exp (-1)) :
    x * (3 - x) / (2 * (1 - x)^2) ≤ 4*x := by
  have hx' : x ≤ 3/8 := by
    apply hxe.trans
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have h : (5/8:ℝ) ≤ 1-x := by linarith
  have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 5/8) h
  apply (div_le_iff₀ (show 0 < 2 * (1-x)^2 by positivity)).mpr
  calc x*(3-x) ≤ x*(8*(1-x)^2) := by
         apply mul_le_mul_of_nonneg_left _ hx
         nlinarith
       _ = _ := by ring
theorem finite_heat_decay (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : (n : ℝ) ≤ u) :
    (∑ k ∈ Finset.range n, (1/2 : ℝ) * (2 * (k + 1 : ℝ) + 1) *
      Real.exp (-(k+1 : ℝ) * (k+2) * u / (2*n))) ≤ 4 * Real.exp (-u/n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu' := hn'.le.trans hu
  let x := Real.exp (-u/n)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hxe : x ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    exact (div_le_iff₀ hn').mpr (by linarith)
  have hx1 : x < 1 := hxe.trans_lt (by rw [Real.exp_lt_one_iff]; norm_num)
  have hsum := hasSum_spin_dimension hx hx1
  refine (Finset.sum_le_sum (g := fun k : ℕ => (1/2 : ℝ) * (2*(k+1 : ℝ)+1) * x^(k+1)) ?_).trans
    ((sum_le_hasSum _ (fun _ _ => by positivity) hsum).trans (spin_dimension_bound hx hxe))
  intro k _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [x]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  field_simp
  nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ k by positivity) (show (0:ℝ) ≤ k+1 by positivity)) hu']
theorem character_projector_norm {G E : Type*} [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (μ : MeasureTheory.Measure G)
    [MeasureTheory.IsProbabilityMeasure μ] (χ : G → ℂ) (A : G → E) (X : E) (d : ℕ)
    (hs : MeasureTheory.Integrable (fun g => ‖χ g‖^2) μ)
    (hn : ∫ g, ‖χ g‖^2 ∂μ = 1) (hA : ∀ g, ‖A g‖ ≤ ‖X‖) :
    ‖(d : ℂ) • ∫ g, χ g • A g ∂μ‖ ≤ (d : ℝ) * ‖X‖ := by
  have hbound : ‖∫ g, χ g • A g ∂μ‖ ≤ ‖X‖ := by
    have h := norm_integral_le_of_norm_le (((integrable_const (1:ℝ)).add hs).mul_const (‖X‖/2))
      (Filter.Eventually.of_forall (fun g => by
        change ‖χ g • A g‖ ≤ (1+‖χ g‖^2)*(‖X‖/2)
        rw [norm_smul]
        calc ‖χ g‖ * ‖A g‖ ≤ ‖χ g‖ * ‖X‖ := mul_le_mul_of_nonneg_left (hA g) (norm_nonneg _)
             _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (‖χ g‖-1)) (norm_nonneg X)]))
    simp [Pi.add_apply,integral_mul_const,integral_add (integrable_const (1:ℝ)) hs,hn] at h
    linarith
  simpa only [norm_smul,Complex.norm_natCast] using mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg d)
end PhaseDiagram.ColdHeat
end
section
open Matrix MeasureTheory WildeQIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PhaseDiagram.ColdHeat
theorem traceNorm_character_integral {ι G : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (χ : G → ℂ) (U : G → Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) (d : ℕ) (hs : Integrable (fun g => ‖χ g‖^2) μ)
    (hn : ∫ g, ‖χ g‖^2 ∂μ = 1)
    (hi : Integrable (fun g => χ g • ((U g : Matrix ι ι ℂ)*X*(U g : Matrix ι ι ℂ)ᴴ)) μ) :
    traceNorm ((d:ℂ) • ∫ g, χ g • ((U g : Matrix ι ι ℂ)*X*(U g : Matrix ι ι ℂ)ᴴ) ∂μ) ≤
      (d:ℝ) * traceNorm X := by
  let Y (g : G) := (U g : Matrix ι ι ℂ)*X*(U g : Matrix ι ι ℂ)ᴴ
  have normY (g : G) : traceNorm (Y g) = traceNorm X := by
    change traceNorm (((U g : Matrix ι ι ℂ)*X)*((star (U g) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) = _
    rw [traceNorm_mul_unitary,traceNorm_unitary_mul]
  have hX : 0 ≤ traceNorm X := (norm_nonneg ((X*1).trace)).trans
    ((BenyOreshkov.AQEC.traceNorm_dual X).1.2 ⟨1,one_mem _,rfl⟩)
  obtain ⟨W,hW,hw⟩ := (BenyOreshkov.AQEC.traceNorm_dual ((d:ℂ) • ∫ g, χ g • Y g ∂μ)).1.1
  let L := ((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulRight ℂ W)).toContinuousLinearMap
  have eval (g : G) : L (χ g • Y g) = χ g • (Y g*W).trace := by
    change ((χ g • Y g)*W).trace = _
    rw [Matrix.smul_mul,Matrix.trace_smul]
  have hL := L.integral_comp_comm hi
  change (∫ g, L (χ g • Y g) ∂μ) = ((∫ g, χ g • Y g ∂μ)*W).trace at hL
  simp_rw [eval] at hL
  have hW' (g : G) : ‖(Y g*W).trace‖ ≤ ‖(traceNorm X : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hX,← normY g]
    exact (BenyOreshkov.AQEC.traceNorm_dual (Y g)).1.2 ⟨W,hW,rfl⟩
  have h := character_projector_norm μ χ (fun g => (Y g*W).trace) (traceNorm X : ℂ) d hs hn hW'
  change traceNorm ((d:ℂ) • ∫ g, χ g • Y g ∂μ) ≤ _
  rw [hw,Matrix.smul_mul,Matrix.trace_smul,← hL]
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hX] using h
noncomputable local instance : MeasurableSpace TauCeti.SU2 := borel _
theorem traceNorm_heat_remainder {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : (n:ℝ) ≤ u) (p : ℕ → Matrix ι ι ℂ)
    (hp : ∀ k ∈ Finset.range n, traceNorm (p k) ≤ 2*(k+1:ℝ)+1) :
    (1/2 : ℝ) * traceNorm (∑ k ∈ Finset.range n,
      (Real.exp (-(k+1:ℝ)*(k+2)*u/(2*n)) : ℂ) • p k) ≤ 4 * Real.exp (-u/n) := by
  let w (k : ℕ) := Real.exp (-(k+1:ℝ)*(k+2)*u/(2*n))
  let Y (k : ℕ) := (w k : ℂ) • p k
  have tri (m : ℕ) : traceNorm (∑ k ∈ Finset.range m,Y k) ≤ ∑ k ∈ Finset.range m,traceNorm (Y k) := by
    induction m with
    | zero => simp [traceNorm]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact (traceNorm_add_le _ _).trans (add_le_add ih le_rfl)
  refine le_trans ?_ (finite_heat_decay n hn u hu)
  apply (mul_le_mul_of_nonneg_left (tri n) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hw : 0 < w k := Real.exp_pos _
  dsimp only [Y]
  rw [traceNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
  change 1/2*(w k*traceNorm (p k)) ≤ 1/2*(2*(k+1:ℝ)+1)*w k
  calc _ ≤ 1/2*(w k*(2*(k+1:ℝ)+1)) := by
         apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp k hk) hw.le)
         norm_num
       _ = _ := by ring
end PhaseDiagram.ColdHeat
end
section
open MeasureTheory AddCircle Matrix MFHeisGibbs Papers.arxiv_2607_21798 WildeQIT
open scoped Matrix.Norms.L2Operator
namespace PhaseDiagram.ColdHeat
attribute [local instance] compact_qubitUnitary
noncomputable local instance : MeasurableSpace QubitUnitary := borel _
local instance : BorelSpace QubitUnitary := ⟨rfl⟩
private theorem traceNorm_average_le {ι G : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (F : G → Matrix ι ι ℂ) (hi : Integrable F μ)
    (C : ℝ) (bound : ∀ g, traceNorm (F g) ≤ C) : traceNorm (∫ g, F g ∂μ) ≤ C := by
  obtain ⟨W,hW,hw⟩ := (BenyOreshkov.AQEC.traceNorm_dual (∫ g, F g ∂μ)).1.1
  let f := ((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulRight ℂ W)).toContinuousLinearMap
  have he (g : G) : ‖f (F g)‖ ≤ C :=
    ((BenyOreshkov.AQEC.traceNorm_dual (F g)).1.2 ⟨W,hW,rfl⟩).trans (bound g)
  rw [hw]
  change ‖f (∫ g, F g ∂μ)‖ ≤ C
  rw [← f.integral_comp_comm hi]
  simpa using norm_integral_le_of_norm_le (integrable_const (μ:=μ) C) (Filter.Eventually.of_forall he)
theorem traceNorm_axialFourierOperator (n ℓ : ℕ) (hℓ : 0 < ℓ)
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (X : Op n) :
    traceNorm (axialFourierOperator (qubitAdjoint n) tor ℓ X) ≤ traceNorm X := by
  let K := axialKernel (T:=1) ℓ
  have hi : Integrable (fun t : AddCircle (1:ℝ) => K t • qubitAdjoint n (tor t) X) haarAddCircle :=
    (K.continuous.smul (((continuous_qubitAdjoint n).comp tor.continuous).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun t : AddCircle (1:ℝ) => ‖K t‖^2) haarAddCircle :=
    (K.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := traceNorm_character_integral haarAddCircle K (fun t => collectiveUnitary n (tor t)) X 1 hs
    (axialKernel_norm_sq_integral ℓ hℓ) hi
  rw [axialFourierOperator_apply _ (continuous_qubitAdjoint n)]
  simpa only [Nat.cast_one,one_smul,one_mul,K,qubitAdjoint_apply] using h
theorem traceNorm_axialRankOperator (n ℓ : ℕ) (hℓ : 0 < ℓ)
    (tor : C(AddCircle (1:ℝ),QubitUnitary)) (X : Op n) :
    traceNorm (axialRankOperator (qubitAdjoint n) tor ℓ X) ≤ (2*(ℓ:ℝ)+1) * traceNorm X := by
  let R := qubitAdjoint n
  let A := axialFourierOperator R tor ℓ
  have hR : Continuous R := continuous_qubitAdjoint n
  have hi : Integrable (fun g : QubitUnitary => R g (A (R g⁻¹ X))) qubitUnitaryHaar :=
    (hR.clm_apply (A.continuous.comp ((hR.comp continuous_inv).clm_apply continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have point (g : QubitUnitary) : traceNorm (R g (A (R g⁻¹ X))) ≤ traceNorm X := by
    rw [traceNorm_qubitAdjoint]
    exact (traceNorm_axialFourierOperator n ℓ hℓ tor _).trans_eq (traceNorm_qubitAdjoint n _ _)
  have average := traceNorm_average_le qubitUnitaryHaar _ hi (traceNorm X) point
  change traceNorm (((2*ℓ+1:ℕ):ℂ) • qubitOperatorTwirl R A X) ≤ _
  rw [traceNorm_smul,Complex.norm_natCast,qubitOperatorTwirl_apply R hR]
  exact_mod_cast mul_le_mul_of_nonneg_left average (by positivity : (0:ℝ) ≤ 2*(ℓ:ℝ)+1)
noncomputable def qubitAxialCircle : C(AddCircle (1:ℝ),QubitUnitary) := ⟨axialRotation,axialRotation_continuous⟩
noncomputable def physicalAxialRank (n ℓ : ℕ) : Op n →L[ℂ] Op n :=
  axialRankOperator (qubitAdjoint n) qubitAxialCircle ℓ
theorem physicalAxialRank_traceNorm (n ℓ : ℕ) (hℓ : 0 < ℓ) (X : Op n) :
    traceNorm (physicalAxialRank n ℓ X) ≤ (2*(ℓ:ℝ)+1) * traceNorm X :=
  traceNorm_axialRankOperator n ℓ hℓ qubitAxialCircle X
end PhaseDiagram.ColdHeat
end
section
open Sl2StarRep Sl2StarRep.IsSl2StarRep
namespace PhaseDiagram.ColdHeat
theorem trace_weighted_equivariant {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {Sz Sp Sm : Module.End ℂ V}
    (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (E L : Module.End ℂ V)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    (hL : ∀ x ∈ casimirSector Sz Sp Sm twoS, L x ∈ casimirSector Sz Sp Sm twoS)
    (a : Fin (twoS+1) → ℂ)
    (ha : ∀ (k : Fin (twoS+1)) x, x ∈ sector Sz Sp Sm twoS (2*(k:ℤ)-twoS) →
      L x = a k • E x) :
    LinearMap.trace ℂ _ (L.restrict hL) =
      (∑ k, a k) * LinearMap.trace ℂ (sector Sz Sp Sm twoS (twoS:ℤ))
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  let T : Module.End ℂ U := L.restrict hL
  have preserve (k) : Set.MapsTo T (S_sub k) (S_sub k) := by
    intro v hv
    change L v.1 ∈ S_fin k
    rw [ha k v.1 hv]
    exact (S_fin k).smul_mem _ (mem_sector_map_of_comm hEz hEp hEm hv)
  rw [LinearMap.trace_eq_sum_trace_restrict hint preserve, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  let e : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
    ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
    ⟨fun _ _ hab ↦ by
       have hh := congrArg (Subtype.val : S_fin k → V) hab
       exact Subtype.ext (Subtype.ext hh),
     fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
  let Ek : Module.End ℂ (S_fin k) := E.restrict
    (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)
  have heq : T.restrict (preserve k) = e.symm.conj (a k • Ek) := by
    apply LinearMap.ext
    intro x
    apply e.injective
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change e ((T.restrict (preserve k)) x) = e (e.symm ((a k • Ek) (e x)))
    rw [e.apply_symm_apply]
    exact Subtype.ext (ha k x.1.1 x.2)
  rw [heq,LinearMap.trace_conj',map_smul,smul_eq_mul]
  congr 1
  exact h.trace_restrict_sector_eq_of_comm hEz hEp hEm
    (by omega) (by omega) ⟨(twoS:ℤ)-(k:ℤ),by omega⟩ (by omega) (by omega) ⟨0,by omega⟩
end PhaseDiagram.ColdHeat
end
section
open Sl2StarRep Sl2StarRep.IsSl2StarRep
namespace PhaseDiagram.ColdHeat
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {Sz Sp Sm : Module.End ℂ V}
omit [FiniteDimensional ℂ V] in
theorem spin_commutant_preserves {E : Module.End ℂ V}
    (hz : E ∘ₗ Sz = Sz ∘ₗ E) (hp : E ∘ₗ Sp = Sp ∘ₗ E) (hm : E ∘ₗ Sm = Sm ∘ₗ E)
    (d : ℕ) : ∀ x ∈ casimirSector Sz Sp Sm d, E x ∈ casimirSector Sz Sp Sm d := by
  intro x hx
  have he := LinearMap.congr_fun (comm_casimirOp_of_comm hz hp hm) x
  simp only [LinearMap.comp_apply] at he
  apply mem_casimirSector_iff.mpr
  rw [← he,mem_casimirSector_iff.mp hx,map_smul]
theorem magnetic_scalars_preserve (h : IsSl2StarRep Sz Sp Sm)
    (L : Module.End ℂ V) (d : ℕ) (a : ℤ → ℂ)
    (ha : ∀ q x, x ∈ sector Sz Sp Sm d q → L x = a q • x) :
    ∀ x ∈ casimirSector Sz Sp Sm d, L x ∈ casimirSector Sz Sp Sm d := by
  change casimirSector Sz Sp Sm d ≤ (casimirSector Sz Sp Sm d).comap L
  conv_lhs => rw [h.casimirSector_eq_iSup_sector]
  apply iSup_le
  intro k x hx
  change L x ∈ casimirSector Sz Sp Sm d
  rw [ha _ _ hx]
  exact Submodule.smul_mem _ _ (mem_casimirSector_iff.mpr (mem_sector_iff.mp hx).1)
theorem axial_rank_trace_pairing (h : IsSl2StarRep Sz Sp Sm) (ℓ j : ℕ)
    (E L : Module.End ℂ V) (hz : E ∘ₗ Sz = Sz ∘ₗ E) (hp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hm : E ∘ₗ Sm = Sm ∘ₗ E)
    (ha : ∀ q x, x ∈ sector Sz Sp Sm (2*j) q → L x = axialMoment ℓ q • x) :
    let W := casimirSector Sz Sp Sm (2*j)
    let hE := spin_commutant_preserves hz hp hm (2*j)
    let hL := magnetic_scalars_preserve h L (2*j) _ ha
    ((2*ℓ+1:ℕ):ℂ) * LinearMap.trace ℂ W ((E.restrict hE) ∘ₗ (L.restrict hL)) =
      if ℓ=j then LinearMap.trace ℂ W (E.restrict hE) else 0 := by
  let d := 2*j
  let hE := spin_commutant_preserves hz hp hm d
  let hL := magnetic_scalars_preserve h L d _ ha
  let ht := LinearMap.trace ℂ (sector Sz Sp Sm d (d:ℤ))
    (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hz hp hm hv))
  have value :
      LinearMap.trace ℂ _ ((E.restrict hE) ∘ₗ (L.restrict hL)) =
        (if ℓ=j then 1 else 0) * ht := by
    let a (k : Fin (d+1)) := axialMoment ℓ (2*(k:ℤ)-d)
    have H := trace_weighted_equivariant h d E (E ∘ₗ L) hz hp hm
      (fun x hx => hE _ (hL x hx)) a (by
        intro k x hx
        simp only [LinearMap.comp_apply, ha _ _ hx,map_smul]
        rfl)
    have hs : (∑ k, a k) = if ℓ=j then 1 else 0 := by
      dsimp [a,d]
      have hs := sum_axialMoment ℓ j
      rw [← Fin.sum_univ_eq_sum_range] at hs
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hs
    rw [hs] at H
    exact H
  have total : LinearMap.trace ℂ _ (E.restrict hE) = ((d+1:ℕ):ℂ)*ht := by
    have H := trace_weighted_equivariant h d E E hz hp hm hE (fun _ => 1) (by simp)
    simpa [ht] using H
  change _ * LinearMap.trace ℂ _ ((E.restrict hE) ∘ₗ (L.restrict hL)) = _
  rw [value]
  by_cases heq : ℓ=j
  · subst ℓ
    simpa [d] using total.symm
  · simp [heq]
end PhaseDiagram.ColdHeat
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
open Set
noncomputable def spinLogRatio (n β t : ℝ) : ℝ :=
  β * t / n + Real.log (n + 2 - t) - Real.log (n + 2 + t) +
    2 * (Real.log (t + 1) - Real.log (t - 1))
theorem hasDerivAt_spinLogRatio {n β t : ℝ} (hn : 0 < n) (ht : 1 < t) (htn : t ≤ n) :
    HasDerivAt (spinLogRatio n β)
      (β / n - 2 * (n + 2) / ((n + 2) ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1)) t := by
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have htp : 0 < t + 1 := by linarith
  have htm : 0 < t - 1 := by linarith
  have h := (((((hasDerivAt_id t).const_mul β).div_const n).add
    (((hasDerivAt_id t).const_sub (n + 2)).log hm.ne')).sub
    (((hasDerivAt_id t).const_add (n + 2)).log hp.ne')).add
    (((((hasDerivAt_id t).add_const 1).log htp.ne').sub
      (((hasDerivAt_id t).sub_const 1).log htm.ne')).const_mul 2)
  change HasDerivAt _ _ _ at h
  convert h using 1 <;> first | rfl | skip
  · simp only [id_eq, mul_one]
    rw [show (n + 2) ^ 2 - t ^ 2 = (n + 2 - t) * (n + 2 + t) by ring,
      show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
    field_simp
    ring
theorem deriv_spinLogRatio_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t ≤ n) :
    deriv (spinLogRatio n β) t ≤ (β - 2) / n - 1 / (n * Real.sqrt n) := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := by linarith
  let a := n + 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hta : t < a := by dsimp [a]; linarith
  have hden : 0 < a ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hta) (add_pos ha ht0)]
  have hdent : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have h₁ : 2 / a + 2 * t ^ 2 / a ^ 3 ≤ 2 * a / (a ^ 2 - t ^ 2) := by
    rw [le_div_iff₀ hden]
    field_simp
    nlinarith [sq_nonneg (t ^ 2)]
  have h₂ : 4 / t ^ 2 ≤ 4 / (t ^ 2 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  have ha' : a ^ 3 ≤ 8 * n ^ 3 := by
    have hle : a ≤ 2 * n := by dsimp [a]; linarith
    calc
      _ ≤ (2 * n) ^ 3 := pow_le_pow_left₀ ha.le hle 3
      _ = _ := by ring
  have h₃ : t ^ 2 / (4 * n ^ 3) ≤ 2 * t ^ 2 / a ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  let u := Real.sqrt n
  have hu : 0 < u := Real.sqrt_pos.mpr hn0
  have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
  have hu4 : 4 ≤ u := by nlinarith
  have h₄ : 2 / (n * u) ≤ t ^ 2 / (4 * n ^ 3) + 4 / t ^ 2 := by
    rw [← hsq]
    field_simp
    nlinarith only [sq_nonneg (t ^ 2 - 4 * u ^ 3)]
  have h₅ : 2 / n - 1 / (n * u) ≤ 2 / a := by
    rw [sub_le_iff_le_add]
    field_simp
    dsimp only [a]
    nlinarith [sq_nonneg (u - 2)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * a / (a ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  rw [sub_div]
  change _ ≤ β / n - 2 / n - 1 / (n * u)
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅
theorem log_spinProbability_sub_log (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    Real.log (spinProbability n β v) - Real.log (spinProbability n β u) =
      spinLogRatio n β (twiceSectorSpin n u + 2) := by
  let j := twiceSectorSpin n u
  let t : ℝ := j + 2
  let N : ℝ := n
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = j + 2 := by dsimp [j]; omega
  have hN : 2 * (v : ℕ) + (j + 2) = (n : ℕ) := by dsimp [j]; omega
  have hNr : (2 : ℝ) * (v : ℕ) + ((j : ℝ) + 2) = N := by dsimp only [N]; exact_mod_cast hN
  have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have htn : t ≤ N := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) v.val]
  let a : ℝ := spinSectorDimension (v.val + 1) j
  let b : ℝ := spinSectorDimension v.val (j + 2)
  have hp := spinProposal_balance v.val j
  change a * spinUpProposal (v.val + 1) j = b * spinDownProposal v.val (j + 2) at hp
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hp
  have hel : a * ((N + 2 - t) * (t + 1) ^ 2) = b * ((N + 2 + t) * (t - 1) ^ 2) := by
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (j : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp at hp
    rw [← hNr]
    dsimp only [t]
    linear_combination 2 * hp
  have hA : 0 < N + 2 - t := by linarith
  have hB : 0 < N + 2 + t := by linarith
  have hC : 0 < t + 1 := by linarith
  have hD : 0 < t - 1 := by linarith
  have ha : 0 < a := by dsimp [a]; exact_mod_cast spinSectorDimension_pos _ _
  have hb : 0 < b := by dsimp [b]; exact_mod_cast spinSectorDimension_pos _ _
  have hlog := congrArg Real.log hel
  rw [Real.log_mul ha.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_mul hA.ne' (by positivity), Real.log_mul hB.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hz : 0 < ∑ i, spinGibbsWeight n β i :=
    Finset.sum_pos (fun i _ => spinGibbsWeight_pos n β i) Finset.univ_nonempty
  have hw := workingEnergy_spin_step n j
  unfold spinProbability
  rw [Real.log_div (spinGibbsWeight_pos n β v).ne' hz.ne',
    Real.log_div (spinGibbsWeight_pos n β u).ne' hz.ne']
  unfold spinGibbsWeight
  rw [hj, hu]
  change Real.log (b * Real.exp (-β * workingEnergy n (((j + 2 : ℕ) : ℝ) / 2))) - _ -
    (Real.log (a * Real.exp (-β * workingEnergy n ((j : ℝ) / 2))) - _) = spinLogRatio N β t
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  simp only [Nat.cast_add, Nat.cast_ofNat] at *
  unfold spinLogRatio
  have hmul : -β * workingEnergy n (((j : ℝ) + 2) / 2) + β * workingEnergy n ((j : ℝ) / 2) =
      β * t / N := by
    dsimp only [t, N]
    linear_combination -β * hw
  linarith only [hlog, hmul]
theorem spinLogRatio_step_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t + 2 ≤ n) :
    spinLogRatio n β (t + 2) ≤ spinLogRatio n β t +
      2 * ((β - 2) / n - 1 / (n * Real.sqrt n)) := by
  have hh (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
    hasDerivAt_spinLogRatio (β := β) (by linarith : 0 < n)
      (ht.trans_le hy.1) (hy.2.trans htn)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
    (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hh y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
  have hle := deriv_spinLogRatio_le (β := β) hn (ht.trans hc.1) (hc.2.le.trans htn)
  rw [he, show t + 2 - t = 2 by ring] at hle
  linarith only [hle]
theorem spinProbability_log_second_difference (n : ℕ+) (hn : 16 ≤ (n : ℕ)) (β : ℝ)
    (a b c : SpinLevel n) (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
    Real.log (spinProbability n β c) - Real.log (spinProbability n β b) ≤
      Real.log (spinProbability n β b) - Real.log (spinProbability n β a) +
        2 * ((β - 2) / n - 1 / ((n : ℝ) * Real.sqrt n)) := by
  have ha := twiceSectorSpin_add n a
  have hb := twiceSectorSpin_add n b
  have hc := twiceSectorSpin_add n c
  have h₁ : twiceSectorSpin n b = twiceSectorSpin n c + 2 := by omega
  have h₂ : twiceSectorSpin n c + 2 + 2 ≤ (n : ℕ) := by omega
  have h₃ : (1 : ℝ) < (twiceSectorSpin n c : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n c)]
  have h := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) h₃
    (by exact_mod_cast h₂)
  have hr := log_spinProbability_sub_log n β a b hab
  rw [h₁, Nat.cast_add, Nat.cast_ofNat] at hr
  linarith only [hr, log_spinProbability_sub_log n β b c hbc, h]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
open scoped Topology ContDiff
noncomputable def spinFreeEnergy (β x : ℝ) : ℝ :=
  -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2)
theorem continuous_spinFreeEnergy (β : ℝ) : Continuous (spinFreeEnergy β) := by
  unfold spinFreeEnergy
  fun_prop
private theorem spinFreeEnergy_deriv_log (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (spinFreeEnergy β)
      (-β / 2 * x + (Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have hplus : 0 < 1 + x := by linarith [hx.1]
  have hminus : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (1 + x) / 2 ≠ 0 := by positivity
  have hp1 : (1 + x) / 2 ≠ 1 := by linarith
  have h := (((hasDerivAt_id x).pow 2).const_mul (-β / 4)).sub
    ((Real.hasDerivAt_binEntropy hp0 hp1).comp x (((hasDerivAt_id x).const_add 1).div_const 2))
  convert h using 1 <;> try rfl
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
  rw [Real.log_div hplus.ne' (by norm_num), Real.log_div hminus.ne' (by norm_num)]
  simp
  ring
theorem deriv_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    deriv (spinFreeEnergy β) x = -β / 2 * x + Real.artanh x := by
  rw [(spinFreeEnergy_deriv_log β hx).deriv, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  ring
private theorem spinFreeEnergy_deriv2_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (spinFreeEnergy β)) (-β / 2 + 1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul (-β / 2)).add
    (((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2)
  have heq : deriv (spinFreeEnergy β) =ᶠ[𝓝 x] fun y =>
      -β / 2 * y + (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (spinFreeEnergy_deriv_log β hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp
    ring
theorem deriv2_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (spinFreeEnergy β) x = -β / 2 + 1 / (1 - x ^ 2) := by
  simpa [iteratedDeriv_succ] using (spinFreeEnergy_deriv2_at β hx).deriv
theorem strictMonoOn_curvature_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioo (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [deriv2_spinFreeEnergy β hx', deriv2_spinFreeEnergy β hy']
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt
  · nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  · nlinarith [sq_lt_sq' (by linarith [hx.1]) hxy]
private theorem spinFreeEnergy_deriv_continuousOn (β : ℝ) :
    ContinuousOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
  intro y hy
  exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
theorem spinFreeEnergy_slope_trial {β : ℝ} (hβ : 0 < β) :
    0 < deriv (spinFreeEnergy β) (1 - Real.exp (-β)) := by
  have h : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < Real.exp (-β) := Real.exp_pos _
  have hx : 1 - Real.exp (-β) ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  rw [(spinFreeEnergy_deriv_log β hx).deriv]
  rw [show 1 - (1 - Real.exp (-β)) = Real.exp (-β) by ring, Real.log_exp]
  have hl : 0 < Real.log (1 + (1 - Real.exp (-β))) := Real.log_pos (by linarith)
  nlinarith [mul_pos hβ hp]
private theorem spinFreeEnergy_low_temperature_data {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      (deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x) ∧
        (∃ a ∈ Ioo (0 : ℝ) 1, deriv (spinFreeEnergy β) a < 0 ∧
          0 < iteratedDeriv 2 (spinFreeEnergy β) a) ∧ Real.sqrt (1 - 2 / β) < m ∧
          ∀ x ∈ Ioo 0 m, deriv (spinFreeEnergy β) x < 0 := by
  let t := Real.sqrt (1 - 2 / β)
  let r := 1 - Real.exp (-β)
  let f := spinFreeEnergy β
  have hβp : 0 < β := by linarith
  have ha : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have ht0 : 0 < t := Real.sqrt_pos.mpr ha
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ha.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht : t ∈ Ico 0 1 := ⟨ht0.le, ht1⟩
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hd_eq {x : ℝ} : deriv (deriv f) x = iteratedDeriv 2 f x := by
    simp [iteratedDeriv_succ]
  have hleft : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht1⟩)
    intro x hx
    rw [interior_Icc] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ⟨hx.1.le, hx.2.trans ht1⟩ ht hx.2
  have hright : StrictMonoOn (deriv f) (Ico t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ht0.le.trans hx.1.le, hx.2⟩ hx.1
  have hDt : deriv f t < 0 := (hleft ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0).trans_eq hD0
  have hDr : 0 < deriv f r := spinFreeEnergy_slope_trial hβp
  have htr : t < r := by
    by_contra! hrt
    have := hleft ⟨le_rfl, ht0.le⟩ ⟨hr0.le, hrt⟩ hr0
    linarith
  have hct : ContinuousOn (deriv f) (Icc t r) :=
    hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2.trans_lt hr1⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc htr.le hct ⟨hDt.le, hDr.le⟩
  have htm : t < m := lt_of_le_of_ne hm.1 (fun h => by rw [← h] at hm0; linarith)
  have hmr : m < r := lt_of_le_of_ne hm.2 (fun h => by rw [h] at hm0; linarith)
  have hm1 := hmr.trans hr1
  have hmp := ht0.trans htm
  have hneg : StrictAntiOn f (Icc 0 m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
  have hpos : StrictMonoOn f (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hm0.symm.trans_lt (hright ⟨htm.le, hm1⟩ ⟨(htm.trans hx.1).le, hx.2⟩ hx.1)
  refine ⟨m, ⟨hmp, hmr⟩, ⟨hm0, ?_, ?_⟩, ?_, htm, ?_⟩
  · rw [← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨hmp.le, hm1⟩ htm
  · intro x hx hxm
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · exact hneg ⟨hx.1, hlt.le⟩ ⟨hmp.le, le_rfl⟩ hlt
    · exact hpos ⟨le_rfl, hm1.le⟩ ⟨hgt.le, hx.2⟩ hgt
  · obtain ⟨a, hta, ham⟩ := exists_between htm
    have ha0 := ht0.trans hta
    have ha1 := ham.trans hm1
    refine ⟨a, ⟨ha0, ha1⟩, ?_, ?_⟩
    · exact (hright ⟨hta.le, ha1⟩ ⟨htm.le, hm1⟩ ham).trans_eq hm0
    · rw [← hcurv]
      exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ha0.le, ha1⟩ hta
  · intro x hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
private theorem spinFreeEnergy_slope_on_left {β a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : deriv (spinFreeEnergy β) a < 0) :
    ∃ d > 0, ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  have hcon : ConvexOn ℝ (Ico 0 1) (deriv (spinFreeEnergy β)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (spinFreeEnergy_deriv_continuousOn β)
    · intro y hy
      rw [interior_Ico] at hy
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ico]
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn.mono Ioo_subset_Ico_self
  have hzero : deriv (spinFreeEnergy β) 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  refine ⟨-deriv (spinFreeEnergy β) a / a, div_pos (neg_pos.mpr hs) ha.1, ?_⟩
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [hzero]
  have hh := hcon.secant_mono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1, hy.2.trans_lt ha.2⟩
    ⟨ha.1.le, ha.2⟩ hy0.ne' ha.1.ne' hy.2
  rw [hzero, sub_zero, sub_zero, sub_zero, sub_zero, div_le_iff₀ hy0] at hh
  simpa [neg_div] using hh
theorem exists_spinFreeEnergy_drift_cut {β : ℝ} (hβ : 2 < β) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ d > 0, 0 < iteratedDeriv 2 (spinFreeEnergy β) a ∧
      ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨_, _, _, ⟨a, ha, hs, hc⟩, _⟩ := spinFreeEnergy_low_temperature_data hβ
  obtain ⟨d, hd, h⟩ := spinFreeEnergy_slope_on_left ha hs
  exact ⟨a, ha, d, hd, hc, h⟩
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
theorem spinLogRatio_left {β n a d t : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) (ht : 1 < t)
    (ha : a < 1) (hd : 0 < d) (hcut : t / (n + 2) ≤ a)
    (hdrift : ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y) :
    min d 1 / Real.sqrt n ≤ spinLogRatio n β t := by
  let x := t / (n + 2)
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n + 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := div_pos ht0 hn2
  have hx1 : x < 1 := hcut.trans_lt ha
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  have htn : t < n + 2 := (div_lt_one hn2).mp hx1
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have hx : x ∈ Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hform : 2 * Real.artanh x = Real.log (n + 2 + t) - Real.log (n + 2 - t) := by
    rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]
    have he : (1 + x) / (1 - x) = (n + 2 + t) / (n + 2 - t) := by
      dsimp [x]
      field_simp
    rw [he, Real.log_div hp.ne' hm.ne']
    ring
  have hphys := hdrift x ⟨hx0.le, hcut⟩
  rw [deriv_spinFreeEnergy β hx] at hphys
  have htemp : β * x ≤ β * t / n := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht0.le hn0 (by linarith)) hβ
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos htp htm)
  rw [Real.log_div htp.ne' htm.ne', inv_div] at hlog
  have hpoly : 2 / t ≤ 2 * (Real.log (t + 1) - Real.log (t - 1)) := by
    have hq : 1 / t ≤ 1 - (t - 1) / (t + 1) := by
      field_simp
      linarith
    linear_combination 2 * hq + 2 * hlog
  have hlarge : d * t / n ≤ 2 * d * x := by
    dsimp only [x]
    field_simp
    linarith only [hn]
  have hu : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsq := Real.sq_sqrt hn0.le
  have hscale : min d 1 / Real.sqrt n ≤ d * t / n + 2 / t := by
    rcases le_or_gt t (Real.sqrt n) with h | h
    · have hh : min d 1 / Real.sqrt n ≤ 1 / t :=
        div_le_div₀ (by norm_num) (min_le_right _ _) ht0 h
      linear_combination hh + (div_nonneg (mul_nonneg hd.le ht0.le) hn0.le) +
        (div_nonneg zero_le_one ht0.le)
    · have hh : min d 1 / Real.sqrt n ≤ d * t / n := by
        calc
          _ ≤ d / Real.sqrt n := div_le_div_of_nonneg_right (min_le_left _ _) hu.le
          _ = d * Real.sqrt n / n := by field_simp; nlinarith only [hsq]
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hd.le) hn0.le
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
  unfold spinLogRatio
  linarith only [hscale, hlarge, hpoly, hphys, hform, htemp]
private theorem spinLogRatio_right_deriv {β n a t H : ℝ} (hn : 2 ≤ n)
    (ht : 1 < t) (htn : t ≤ n) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hcut : a ≤ t / (n + 2)) (hH : 0 < H) (hdef : β + H = 2 / (1 - a ^ 2))
    (hsize : 4 * β ≤ H * n) : deriv (spinLogRatio n β) t ≤ -H / (4 * n) := by
  have hn0 : 0 < n := by linarith
  let A := n + 2
  have hA : 0 < A := by dsimp [A]; linarith
  have htA : t < A := by dsimp [A]; linarith
  have ht0 : 0 < t := by linarith
  have hgap : 0 < 1 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1 + a by linarith [ha.1])]
  have hmat : 0 < A ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr htA) (add_pos hA ht0)]
  have hc : a * A ≤ t := (le_div_iff₀ hA).mp hcut
  have hmain : (β + H) / A ≤ 2 * A / (A ^ 2 - t ^ 2) := by
    rw [hdef, div_div, div_le_div_iff₀ (mul_pos hgap hA) hmat]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg ha.1.le hA.le) hc 2]
  have hd : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have hbase : β / n - (β + H) / A ≤ -H / (4 * n) := by
    field_simp
    dsimp only [A]
    nlinarith only [hsize, mul_nonneg hH.le (sub_nonneg.mpr hn)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * A / (A ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  linarith only [hbase, hmain, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd.le]
theorem exists_low_temperature_logRatio_drift {β : ℝ} (hβ : 2 < β) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  obtain ⟨a, ha, d, hd, hcurv, hdrift⟩ := exists_spinFreeEnergy_drift_cut hβ
  have hβp : 0 < β := by linarith
  let H := 2 / (1 - a ^ 2) - β
  have hH : 0 < H := by
    dsimp [H]
    rw [deriv2_spinFreeEnergy β ⟨by linarith [ha.1], ha.2⟩] at hcurv
    linear_combination 2 * hcurv
  have hdef : β + H = 2 / (1 - a ^ 2) := by dsimp [H]; ring
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * β / H)
  let c := min (min d 1) (H / 2)
  have hc : 0 < c := lt_min (lt_min hd zero_lt_one) (by positivity)
  refine ⟨c, hc, max 2 K, ?_⟩
  intro n hn t ht htn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsize : 4 * β ≤ H * n := by
    have h := (div_le_iff₀ hH).mp (hK.trans hKn)
    linarith only [h]
  have hn0 : 0 < (n : ℝ) := by linarith
  by_cases hcut : t / (n + 2 : ℝ) ≤ a
  · exact Or.inl ((div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (spinLogRatio_left hβp.le hn2 ht ha.2 hd hcut hdrift))
  · right
    have hda (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
      hasDerivAt_spinLogRatio (β := β) hn0 (ht.trans_le hy.1) (hy.2.trans htn)
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
      (fun z hz => (hda z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hda z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
    have hyc : a ≤ y / (n + 2 : ℝ) := (le_of_not_ge hcut).trans
      (div_le_div_of_nonneg_right hy.1.le (by positivity))
    have hle := spinLogRatio_right_deriv hn2 (ht.trans hy.1) (hy.2.le.trans htn)
      ha hyc hH hdef hsize
    rw [he, show t + 2 - t = 2 by ring] at hle
    have hch : c / (n : ℝ) ≤ (H / 2) / n :=
      div_le_div_of_nonneg_right (min_le_right _ _) hn0.le
    have hh : 2 * (-H / (4 * n)) = -((H / 2) / (n : ℝ)) := by ring
    linarith only [hle, hch, hh]
private theorem exists_noncritical_logRatio_drift {β : ℝ} (hβ : β ≠ 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  rcases lt_or_gt_of_ne hβ with h | h
  · refine ⟨2 * (2 - β), by linarith, 16, fun n hn t ht htn => Or.inr ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hh := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) ht htn
    have hz : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    linear_combination hh + 2 * hz
  · exact exists_low_temperature_logRatio_drift h
noncomputable def spinCDFWidth (n : ℕ+) (β A : ℝ) : ℝ :=
  A * (n : ℝ) ^ (if β = 2 then 3 / 4 else 1 / 2 : ℝ)
theorem exists_spinProbability_drift (β : ℝ) :
    ∃ A > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      let W := spinCDFWidth n β A
      1 ≤ W ∧ ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
        1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
        Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
          Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2 := by
  by_cases hb : β = 2
  · subst β
    refine ⟨1, zero_lt_one, 16, fun n hn => ?_⟩
    let w := (n : ℝ) ^ (3 / 4 : ℝ)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    have he : spinCDFWidth n 2 1 = w := by simp [spinCDFWidth, w]
    have hsq : w ^ 2 = (n : ℝ) * Real.sqrt n := by
      dsimp only [w]
      rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn0.ne']
      ring
    rw [he]
    refine ⟨Real.one_le_rpow hn1 (by norm_num), fun v u z hv hu => Or.inr ?_⟩
    have h := spinProbability_log_second_difference n hn 2 z u v hu hv
    have hpos : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    rw [hsq]
    linear_combination h + hpos
  · obtain ⟨c, hc, N, hdrift⟩ := exists_noncritical_logRatio_drift hb
    let A := max 1 (1 / c)
    have hA : 1 ≤ A := le_max_left _ _
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hAc : 1 ≤ c * A := by
      have := (div_le_iff₀ hc).mp (le_max_right 1 (1 / c))
      linarith only [this]
    have hAc2 : 1 ≤ c * A ^ 2 := by
      have hm : A ≤ A ^ 2 := by nlinarith [mul_nonneg hA0.le (sub_nonneg.mpr hA)]
      exact hAc.trans (mul_le_mul_of_nonneg_left hm hc.le)
    refine ⟨A, hA0, N, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    let u := Real.sqrt (n : ℝ)
    have hu : 0 < u := Real.sqrt_pos.mpr hn0
    have hu1 : 1 ≤ u := (Real.one_le_sqrt).mpr hn1
    have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
    have he : spinCDFWidth n β A = A * u := by simp [spinCDFWidth, hb, u, Real.sqrt_eq_rpow]
    rw [he]
    refine ⟨one_le_mul_of_one_le_of_one_le hA hu1, fun v y z hv hy => ?_⟩
    have hvn := twiceSectorSpin_add n v
    have hyn := twiceSectorSpin_add n y
    have hzn := twiceSectorSpin_add n z
    let t : ℝ := twiceSectorSpin n v + 2
    have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n v)]
    have htn : t + 2 ≤ n := by
      dsimp only [t]
      exact_mod_cast (show twiceSectorSpin n v + 2 + 2 ≤ (n : ℕ) by omega)
    have hj : twiceSectorSpin n y = twiceSectorSpin n v + 2 := by omega
    have hlog₁ := log_spinProbability_sub_log n β y v hv
    have hlog₂ := log_spinProbability_sub_log n β z y hy
    rw [hj, Nat.cast_add, Nat.cast_ofNat] at hlog₂
    rcases hdrift n hn t ht htn with hl | hr
    · left
      rw [hlog₁]
      refine le_trans ?_ hl
      change 1 / (A * u) ≤ c / u
      field_simp
      linarith only [hAc]
    · right
      rw [hlog₁, hlog₂]
      apply le_trans hr
      have hs : 1 / (A * u) ^ 2 ≤ c / n := by
        rw [mul_pow, hsq]
        field_simp
        linarith only [hAc2]
      linarith only [hs]
end
end Papers.arxiv_2607_21798
end
section
section
namespace PaperLib
open Finset Real
private theorem sum_range_le_of_eventual_ratio {f : ℕ → ℝ} {n A : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hf : ∀ k ≤ n, 0 ≤ f k) (hmono : ∀ k < n, f (k + 1) ≤ f k)
    (hratio : ∀ k < n, A ≤ k → (W + 1) * f (k + 1) ≤ W * f k) :
    ∑ k ∈ range (n + 1), f k ≤ (W + 1 + A) * f 0 := by
  suffices bound : ∀ r k : ℕ, k + r ≤ n →
      ∑ j ∈ range (r + 1), f (k + j) ≤ (W + 1 + (↑(A - k) : ℝ)) * f k by
    simpa using bound n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [Nat.zero_add, sum_range_one, Nat.add_zero]
    have hfk := hf k (by omega)
    have hA : (0 : ℝ) ≤ ↑(A - k) := by positivity
    nlinarith [mul_nonneg hfk (add_nonneg hW hA)]
  | succ r ih =>
    intro k hk
    rw [sum_range_succ' _ (r + 1)]
    simp only [Nat.add_zero, ← Nat.add_assoc]
    have hb := ih (k + 1) (by omega)
    simp only [Nat.add_right_comm k 1] at hb
    apply (add_le_add_left hb (f k)).trans
    by_cases hAk : A ≤ k
    · simp only [Nat.sub_eq_zero_of_le hAk,
        Nat.sub_eq_zero_of_le (show A ≤ k + 1 by omega), Nat.cast_zero, add_zero]
      linarith [hratio k (by omega) hAk]
    · have hdiff : A - k = (A - (k + 1)) + 1 := by omega
      rw [hdiff, Nat.cast_add, Nat.cast_one]
      have hc : 0 ≤ W + 1 + (↑(A - (k + 1)) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hmono k (by omega)) hc]
private theorem sum_range_le_of_log_decay {f : ℕ → ℝ} {n : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hf : ∀ k ≤ n, 0 < f k)
    (hstart : 0 < n → 0 ≤ log (f 0) - log (f 1))
    (hstep : ∀ k, k + 1 < n → 0 ≤ log (f k) - log (f (k + 1)) →
      1 / W ≤ log (f (k + 1)) - log (f (k + 2)) ∨
      log (f k) - log (f (k + 1)) + 1 / W ^ 2 ≤ log (f (k + 1)) - log (f (k + 2))) :
    ∑ k ∈ range (n + 1), f k ≤ 4 * W * f 0 := by
  have hWp : 0 < W := by linarith
  let d (k : ℕ) := log (f k) - log (f (k + 1))
  have hd (k) (hk : k < n) : 1 / W ≤ d k ∨ (k : ℝ) / W ^ 2 ≤ d k := by
    induction k with
    | zero => exact Or.inr (by simpa [d] using hstart hk)
    | succ k ih =>
      obtain ha | ha := ih (by omega)
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · exact Or.inl (by dsimp [d] at *; linarith [show 0 ≤ 1 / W ^ 2 by positivity])
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · right
          rw [Nat.cast_succ, add_div]
          exact (add_le_add_left ha _).trans hb
  have hnonneg (k) (hk : k < n) : 0 ≤ d k := by
    obtain ha | ha := hd k hk <;> exact le_trans (by positivity) ha
  have hmono (k) (hk : k < n) : f (k + 1) ≤ f k :=
    (Real.log_le_log_iff (hf _ (by omega)) (hf _ (by omega))).mp (sub_nonneg.mp (hnonneg k hk))
  have hratio (k) (hk : k < n) (hA : ⌈W⌉₊ ≤ k) : (W + 1) * f (k + 1) ≤ W * f k := by
    have hWk : W ≤ k := (Nat.le_ceil W).trans (by exact_mod_cast hA)
    have hrate : 1 / W ≤ d k := by
      obtain ha | ha := hd k hk
      · exact ha
      · apply le_trans _ ha
        apply (le_div_iff₀ (by positivity : 0 < W ^ 2)).2
        rwa [pow_two, ← mul_assoc, one_div_mul_cancel hWp.ne', one_mul]
    have hr := (Real.add_one_le_exp (d k))
    have he : Real.exp (d k) = f k / f (k + 1) := by
      dsimp [d]
      rw [← Real.log_div (hf _ (by omega)).ne' (hf _ (by omega)).ne',
        Real.exp_log (div_pos (hf _ (by omega)) (hf _ (by omega)))]
    rw [he] at hr
    have hb := (le_div_iff₀ (hf (k + 1) (by omega))).mp ((add_le_add_left hrate 1).trans hr)
    have hc := mul_le_mul_of_nonneg_left hb hWp.le
    calc
      (W + 1) * f (k + 1) = W * ((1 / W + 1) * f (k + 1)) := by
        rw [← mul_assoc, mul_add, mul_one_div_cancel hWp.ne', mul_one, add_comm]
      _ ≤ W * f k := hc
  apply (sum_range_le_of_eventual_ratio hWp.le (fun k hk ↦ (hf k hk).le) hmono hratio).trans
  apply mul_le_mul_of_nonneg_right _ (hf 0 (by omega)).le
  linarith [Nat.ceil_lt_add_one hWp.le]
theorem min_sum_Icc_le_of_logSlope_drop {w : ℕ → ℝ} {m N : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hm : m ≤ N) (hw : ∀ i ≤ N, 0 < w i)
    (hdrop : ∀ i, i + 1 < N →
      1 / W ≤ log (w (i + 1)) - log (w i) ∨
      log (w (i + 2)) - log (w (i + 1)) ≤ log (w (i + 1)) - log (w i) - 1 / W ^ 2) :
    min (∑ i ∈ Icc 0 m, w i) (∑ i ∈ Icc m N, w i) ≤ 4 * W * w m := by
  have hWp : 0 < W := by linarith
  by_cases hmN : m = N
  · subst N
    apply (min_le_right ..).trans
    simp only [Icc_self, sum_singleton]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * W - 1) (hw m (by omega)).le]
  by_cases hdir : log (w (m + 1)) ≤ log (w m)
  · apply (min_le_right ..).trans
    have hr := sum_range_le_of_log_decay (f := fun k ↦ w (m + k)) (n := N - m) hW
      (fun k hk ↦ hw _ (by omega)) (fun _ ↦ by simpa using sub_nonneg.mpr hdir) (by
        intro k hk hs
        right
        obtain h | h := hdrop (m + k) (by omega)
        · exfalso
          simp only [Nat.add_assoc] at h
          linarith [show 0 < 1 / W by positivity]
        · simp only [Nat.add_assoc] at h
          linarith)
    have he : Icc m N = Ico m (N + 1) := by ext k; simp
    rw [he, sum_Ico_eq_sum_range, show N + 1 - m = N - m + 1 by omega]
    simpa using hr
  · apply (min_le_left ..).trans
    have hl := sum_range_le_of_log_decay (f := fun k ↦ w (m - k)) (n := m) hW
      (fun k _ ↦ hw _ (by omega)) (by
        intro hpos
        obtain h | h := hdrop (m - 1) (by omega)
        all_goals rw [show m - 1 + 1 = m by omega] at h
        · simp only [Nat.sub_zero]
          linarith [show 0 < 1 / W by positivity]
        · rw [show m - 1 + 2 = m + 1 by omega] at h
          simp only [Nat.sub_zero]
          linarith [show 0 ≤ 1 / W ^ 2 by positivity]) (by
        intro k hk _
        obtain h | h := hdrop (m - (k + 2)) (by omega)
        all_goals rw [show m - (k + 2) + 1 = m - (k + 1) by omega] at h
        · exact Or.inl h
        · rw [show m - (k + 2) + 2 = m - k by omega] at h
          exact Or.inr (by linarith))
    rw [← Nat.range_succ_eq_Icc_zero, ← sum_range_reflect w]
    simpa using hl
end PaperLib
end
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
theorem spinProbability_pos (n : ℕ+) (β : ℝ) (m : SpinLevel n) : 0 < spinProbability n β m :=
  div_pos (spinGibbsWeight_pos n β m)
    (sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) univ_nonempty)
def spinLevelFromBottom (n : ℕ+) (i : ℕ) : SpinLevel n :=
  ⟨(n : ℕ) / 2 - i, by omega⟩
private theorem spinCDF_of_drift {n : ℕ+} {β W : ℝ} (hW : 1 ≤ W)
    (hd : ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
      1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
      Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
        Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2)
    (m : SpinLevel n) :
    min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
      4 * W * spinProbability n β m := by
  let N := (n : ℕ) / 2
  let j := N - m.val
  let w := fun i ↦ spinProbability n β (spinLevelFromBottom n i)
  have hm : m.val ≤ N := Nat.le_of_lt_succ m.isLt
  have h := PaperLib.min_sum_Icc_le_of_logSlope_drop (w := w) (N := N) hW
    (show j ≤ N from Nat.sub_le ..) (fun i _ ↦ spinProbability_pos ..) (by
      intro i hi
      apply hd
      all_goals dsimp [spinLevelFromBottom, N] at *; omega)
  have hleft : (∑ i ∈ Icc 0 j, w i) = ∑ u ∈ Ici m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      simp only [mem_Icc] at hi
      apply mem_Ici.mpr
      change m.val ≤ N - i
      dsimp [j] at hi
      omega
    · intro u hu
      replace hu := mem_Ici.mp hu
      change m.val ≤ u.val at hu
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le_sub_left hu _⟩
    · intro i hi
      change N - (N - i) = i
      have := (mem_Icc.mp hi).2
      dsimp [j] at this
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hright : (∑ i ∈ Icc j N, w i) = ∑ u ∈ Iic m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      apply mem_Iic.mpr
      change N - i ≤ m.val
      have hh := (mem_Icc.mp hi).1
      dsimp [j] at hh
      omega
    · intro u hu
      replace hu := mem_Iic.mp hu
      change u.val ≤ m.val at hu
      exact mem_Icc.mpr ⟨Nat.sub_le_sub_left hu _, Nat.sub_le ..⟩
    · intro i hi
      change N - (N - i) = i
      have hh := (mem_Icc.mp hi).2
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hm' : spinLevelFromBottom n j = m := by
    apply Fin.ext
    change N - (N - m.val) = m.val
    omega
  rw [hleft, hright] at h
  simpa only [w, hm'] using h
theorem spinProbability_cumulative_bound (β : ℝ) :
    ∃ C > 0, ∀ (n : ℕ+) (m : SpinLevel n),
      min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
        spinCDFWidth n β C * spinProbability n β m := by
  obtain ⟨A, hA, N, hd⟩ := exists_spinProbability_drift β
  let B (n : ℕ+) := ∑ u, 1 / spinProbability n β u
  have hB n : 0 ≤ B n := sum_nonneg fun _ _ ↦ (one_div_pos.mpr (spinProbability_pos ..)).le
  let S := ∑ k ∈ range N, B k.succPNat
  let C := 4 * A + S
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ hB _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n m ↦ ?_⟩
  let p := spinProbability n β
  have hp := spinProbability_pos n β m
  let r : ℝ := if β = 2 then 3 / 4 else 1 / 2
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have hr : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow hn₁ (by dsimp [r]; split <;> norm_num)
  by_cases hn : N ≤ (n : ℕ)
  · obtain ⟨hw, hdrop⟩ := hd n hn
    refine (spinCDF_of_drift hw hdrop m).trans ?_
    apply mul_le_mul_of_nonneg_right _ hp.le
    change 4 * (A * (n : ℝ) ^ r) ≤ C * (n : ℝ) ^ r
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (by positivity)
  · have hni := n.natPred_add_one
    have hk : n.natPred ∈ range N := mem_range.mpr (by omega)
    have hb := single_le_sum (fun k (_ : k ∈ range N) ↦ hB k.succPNat) hk
    rw [PNat.succPNat_natPred] at hb
    have hm := single_le_sum (fun u (_ : u ∈ univ) ↦
      (one_div_pos.mpr (spinProbability_pos n β u)).le) (mem_univ m)
    have hmc : 1 / (p m) ≤ C := by change _ ≤ B n at hm; dsimp [C]; linarith only [hm, hb, hA]
    have htot : (∑ u ∈ Ici m, p u) ≤ 1 := by
      rw [← spinProbability_sum n β]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (spinProbability_pos ..).le)
    refine (min_le_left ..).trans (htot.trans ?_)
    change 1 ≤ (C * (n : ℝ) ^ r) * p m
    exact ((div_le_iff₀ hp).mp hmc).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hr) hp.le)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinEdgeCapacity (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) : ℝ :=
  spinProbability n β i.castSucc * spinRate n β i.succ i.castSucc
theorem spinProbability_detailed_balance (n : ℕ+) (β : ℝ) (u v : SpinLevel n) :
    spinProbability n β u * spinRate n β v u = spinProbability n β v * spinRate n β u v := by
  unfold spinProbability
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, spinRate_detailed_balance]
theorem spinEdgeCapacity_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (i : Fin ((n : ℕ) / 2)),
      c * n / spinCDFWidth n β 1 *
        min (∑ u ∈ Iic i.castSucc, spinProbability n β u)
          (∑ u ∈ Ici i.succ, spinProbability n β u) ≤
      spinEdgeCapacity n β i := by
  obtain ⟨C, hC, htail⟩ := spinProbability_cumulative_bound β
  refine ⟨Real.exp (-β) / (12 * C), by positivity, fun n i ↦ ?_⟩
  let p := spinProbability n β
  let m := i.castSucc
  let l := ∑ u ∈ Iic m, p u
  let r := ∑ u ∈ Ici i.succ, p u
  let w := spinCDFWidth n β 1
  have hw : 0 < w := by dsimp [w, spinCDFWidth]; positivity
  have hwC : spinCDFWidth n β C = C * w := by simp [spinCDFWidth, w]
  have hr : r ≤ ∑ u ∈ Ici m, p u := by
    apply sum_le_sum_of_subset_of_nonneg (Ici_subset_Ici.mpr (Fin.castSucc_le_succ i))
    exact fun j _ _ ↦ (spinProbability_pos n β j).le
  have hcut : min l r ≤ C * w * p m :=
    (min_comm l r).le.trans ((min_le_min_right _ hr).trans (hwC ▸ htail n m))
  have hscale : 0 ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w := by positivity
  calc
    _ ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w * (C * w * p m) :=
      mul_le_mul_of_nonneg_left hcut hscale
    _ = p m * ((n : ℝ) * Real.exp (-β) / 12) := by field_simp
    _ ≤ spinEdgeCapacity n β i :=
      mul_le_mul_of_nonneg_left (spinRate_down_lower n hβ _ _ rfl) (spinProbability_pos ..).le
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
private theorem sum_consecutive_pairs {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∑ u, ∑ v, if v.val = u.val + 1 then f u v else 0) =
      ∑ i : Fin N, f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have hz : (∑ v : Fin (N + 1), if v.val = (Fin.last N).val + 1 then f (Fin.last N) v else 0) = 0 :=
    sum_eq_zero fun v _ ↦ if_neg (by have := v.isLt; simp only [Fin.val_last]; omega)
  rw [hz, add_zero]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i.succ]
  · simp
  · intro j _ hj
    exact if_neg (fun h ↦ hj (Fin.ext h))
  · simp
theorem path_sum_adjacent {N : ℕ} (T : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hT : ∀ u v, u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → T u v = 0) :
    (∑ u, ∑ v, T u v) = (∑ i : Fin N, T i.castSucc i.succ) + ∑ i : Fin N, T i.succ i.castSucc := by
  have hsplit (u v : Fin (N + 1)) : T u v =
      (if v.val = u.val + 1 then T u v else 0) + (if u.val = v.val + 1 then T u v else 0) := by
    by_cases h₁ : v.val = u.val + 1
    · have h₂ : u.val ≠ v.val + 1 := by omega
      rw [if_neg h₂, if_pos h₁, add_zero]
    by_cases h₂ : u.val = v.val + 1
    · rw [if_neg h₁, if_pos h₂, zero_add]
    simp only [if_neg h₁, if_neg h₂, add_zero, hT u v h₂ h₁]
  trans ∑ u, ∑ v, ((if v.val = u.val + 1 then T u v else 0) +
    (if u.val = v.val + 1 then T u v else 0))
  · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ hsplit u v
  simp only [sum_add_distrib]
  rw [sum_consecutive_pairs, Finset.sum_comm (f := fun u v : Fin (N + 1) ↦
    if u.val = v.val + 1 then T u v else 0), sum_consecutive_pairs]
private def edgeIndicator {N : ℕ} (i : Fin N) (x : Fin (N + 1)) : ℝ :=
  if i.castSucc < x then 1 else 0
private theorem path_telescope {N : ℕ} (g : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    ∑ i, edgeIndicator i x * (g i.succ - g i.castSucc) = g x - g 0 := by
  induction x using Fin.induction with
  | zero => simp [edgeIndicator]
  | succ i ih =>
    have hstep (j : Fin N) : edgeIndicator j i.succ = edgeIndicator j i.castSucc +
        if j = i then 1 else 0 := by
      simp only [edgeIndicator, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_ge, h.not_gt, h.ne']
    simp_rw [hstep, add_mul, sum_add_distrib]
    rw [ih]
    simp [ite_mul]
private theorem path_partition {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    (∑ u ∈ Iic i.castSucc, p u) + (∑ u ∈ Ici i.succ, p u) = ∑ u, p u := by
  rw [← sum_union]
  · congr 1
    ext u
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    change u.val ≤ i.val ∨ i.val + 1 ≤ u.val
    omega
  · apply disjoint_left.mpr
    intro u hl hr
    have h₁ := mem_Iic.mp hl
    have h₂ := mem_Ici.mp hr
    exact (not_le_of_gt Fin.castSucc_lt_succ) (h₂.trans h₁)
private theorem path_median {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) :
    ∃ m : Fin (N + 1), ∀ i : Fin N,
      (i.castSucc < m →
        ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc →
        ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u) := by
  classical
  let A := univ.filter fun x : Fin (N + 1) ↦ 1 / 2 ≤ ∑ u ∈ Iic x, p u
  have hlast : (Iic (Fin.last N)) = univ := by ext u; simp [Fin.le_last]
  have hA : A.Nonempty := ⟨Fin.last N, mem_filter.mpr ⟨mem_univ _, by rw [hlast, hnorm]; norm_num⟩⟩
  let m := A.min' hA
  have hm : 1 / 2 ≤ ∑ u ∈ Iic m, p u := (mem_filter.mp (A.min'_mem hA)).2
  refine ⟨m, fun i ↦ ?_⟩
  have hpart := (path_partition p i).trans hnorm
  constructor
  · intro hlt
    have hn : i.castSucc ∉ A := fun h ↦ hlt.not_ge (A.min'_le _ h)
    have hh : ∑ u ∈ Iic i.castSucc, p u < 1 / 2 :=
      lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩))
    linarith
  · intro hle
    have hh := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hle) (fun u _ _ ↦ hp u)
    linarith only [hh, hpart, hm]
private theorem path_anchored_sum {N : ℕ} (p g : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    ∑ x, p x * (g x - g m) =
      ∑ i : Fin N, (∑ x, p x * (edgeIndicator i x - edgeIndicator i m)) *
        (g i.succ - g i.castSucc) := by
  calc
    _ = ∑ x, ∑ i : Fin N, p x * (edgeIndicator i x - edgeIndicator i m) *
        (g i.succ - g i.castSucc) := by
      apply sum_congr rfl
      intro x _
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, path_telescope]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]
private theorem path_coefficient {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) (m : Fin (N + 1)) (i : Fin N)
    (hm : (i.castSucc < m → ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc → ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u)) :
    |∑ x, p x * (edgeIndicator i x - edgeIndicator i m)| =
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := by
  have hset : univ.filter (fun x : Fin (N + 1) ↦ i.castSucc < x) = Ici i.succ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    change i.val < x.val ↔ i.val + 1 ≤ x.val
    omega
  have hright : (∑ x, p x * edgeIndicator i x) = ∑ u ∈ Ici i.succ, p u := by
    simp only [edgeIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, hset]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hright, hnorm]
  have hpart := (path_partition p i).trans hnorm
  rcases lt_or_ge i.castSucc m with h | h
  · rw [edgeIndicator, if_pos h, one_mul, min_eq_left (hm.1 h)]
    have hh := sum_nonneg (s := Iic i.castSucc) (fun u _ ↦ hp u)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [edgeIndicator, if_neg (not_lt_of_ge h), mul_zero, sub_zero,
      abs_of_nonneg (sum_nonneg fun u _ ↦ hp u), min_eq_right (hm.2 h)]
theorem path_dirichlet_cheeger {N : ℕ} (p : Fin (N + 1) → ℝ) (c : Fin N → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hnorm : ∑ u, p u = 1) (hc : ∀ i, 0 ≤ c i)
    {Φ B : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hcut : ∀ i : Fin N, Φ * min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) ≤ c i)
    (hdeg : ∀ u : Fin (N + 1),
      (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) ≤ B * p u)
    (f : Fin (N + 1) → ℝ) :
    Φ ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * B * ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2 := by
  obtain ⟨m, hm⟩ := path_median hp hnorm
  let g := fun u ↦ f u - f m
  let S := ∑ u, p u * (g u) ^ 2
  let E := ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2
  let K (i : Fin N) := ∑ x, p x * (edgeIndicator i x - edgeIndicator i m)
  let d (i : Fin N) := g i.succ - g i.castSucc
  let b (i : Fin N) := g i.succ + g i.castSucc
  have hS : 0 ≤ S := sum_nonneg fun u _ ↦ mul_nonneg (hp u) (sq_nonneg _)
  have hE : 0 ≤ E := sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have he : (∑ i, c i * (d i) ^ 2) = E := by
    dsimp [E, d, g]
    simp only [sub_sub_sub_cancel_right]
  have hrepr : S = ∑ i, K i * (d i * b i) := by
    have h := path_anchored_sum p (fun x ↦ (g x) ^ 2) m
    have h0 : g m = 0 := sub_self _
    have hadd (i : Fin N) : g i.succ ^ 2 - g i.castSucc ^ 2 = d i * b i := by
      dsimp [d, b]
      ring
    simpa only [h0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
      hadd, S, K] using h
  have hL : Φ * S ≤ ∑ i, c i * |d i| * |b i| := by
    rw [hrepr, mul_sum]
    apply sum_le_sum
    intro i _
    have kk := (path_coefficient hp hnorm m i (hm i))
    have hi : Φ * |K i| ≤ c i := by dsimp only [K]; rw [kk]; exact hcut i
    calc
      _ ≤ Φ * |K i * (d i * b i)| := mul_le_mul_of_nonneg_left (le_abs_self _) hΦ
      _ = (Φ * |K i|) * (|d i| * |b i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ c i * |d i| * |b i| := by
        rw [mul_assoc (c i)]
        exact mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsumB : (∑ i, c i * b i ^ 2) ≤ 2 * B * S := by
    have hpoint (i : Fin N) : b i ^ 2 ≤ 2 * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      dsimp [b]
      nlinarith only [sq_nonneg (g i.succ - g i.castSucc)]
    have hid (i : Fin N) :
        (∑ u, (if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2) =
          c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      have hf (u : Fin (N + 1)) : (if u = i.castSucc ∨ u = i.succ then c i else 0) =
          (if u = i.castSucc then c i else 0) + (if u = i.succ then c i else 0) := by
        have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
        by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
      simp only [hf, add_mul, ite_mul, zero_mul, sum_add_distrib]
      simp [mul_add]
    calc
      _ ≤ ∑ i, 2 * (c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2)) := by
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hc i)]
      _ = 2 * ∑ u, (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2 := by
        rw [← mul_sum]
        simp_rw [← hid, sum_mul]
        rw [sum_comm]
      _ ≤ 2 * ∑ u, B * p u * (g u) ^ 2 := by
        gcongr with u
        exact hdeg u
      _ = _ := by dsimp only [S]; simp only [mul_assoc, mul_sum]
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin N))
    (r := fun i ↦ c i * |d i| * |b i|) (f := fun i ↦ c i * (d i) ^ 2)
    (g := fun i ↦ c i * (b i) ^ 2) (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _))
    (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)) (by
      intro i _
      apply le_of_eq
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring)
  rw [he] at hCS
  have hfin : Φ ^ 2 * S ≤ 2 * B * E := by
    rcases hS.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = (Φ * S) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hΦ hS) hL 2
      _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumB hE
      _ = _ := by ring
  have hvar : (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤ S := by
    let μ := ∑ v, p v * f v
    have hh (a : ℝ) : ∑ u, p u * (f u - a) ^ 2 =
        (∑ u, p u * (f u) ^ 2) - 2 * a * μ + a ^ 2 := by
      have heq (u) : p u * (f u - a) ^ 2 =
          p u * (f u) ^ 2 - (2 * a) * (p u * f u) + a ^ 2 * p u := by ring
      simp only [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, mul_one, μ]
    change (∑ u, p u * (f u - μ) ^ 2) ≤ ∑ u, p u * (f u - f m) ^ 2
    rw [hh, hh]
    nlinarith only [sq_nonneg (μ - f m)]
  exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg Φ)).trans hfin
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Sl2StarRep
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
variable {ι d a : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [Fintype a]
omit [DecidableEq d] in
theorem projector_component (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    P v * sectorComponent E P J ω =
      ∑ u, if E v - E u = ω then P v * J * P u else 0 := by
  classical
  simp only [sectorComponent, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero,
    ← mul_assoc, hP, ite_mul, zero_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
omit [DecidableEq d] in
private theorem component_gain (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * P v * B =
      ∑ u, if E v - E u = ω then P u * (Jᴴ * P v * J) * P u else 0 := by
  classical
  intro B
  have hpp (A : Matrix d d ℂ) : P v * (P v * A) = P v * A := by
    rw [← mul_assoc, hP, if_pos rfl]
  have heq : Bᴴ * P v * B = (P v * B)ᴴ * (P v * B) := by
    simp only [Matrix.conjTranspose_mul, hstar, mul_assoc, hpp]
  rw [heq]
  change (P v * sectorComponent E P J ω)ᴴ * (P v * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E v - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (k : ι) : E v - E k = ω ↔ k = u := by
      constructor
      · intro hk
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, hpp]
  · push Not at hex
    simp [hex]
omit [DecidableEq ι] [Fintype d] [DecidableEq d] in
private theorem frequency_sum (E : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ u, f u ∈ sectorFrequencies E) (w : ℝ → ℝ) (X : a → ι → Matrix d d ℂ) :
    ∑ ω ∈ sectorFrequencies E, w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, w (f u) • ∑ q, X q u := by
  classical
  have hex (ω : ℝ) : w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, if f u = ω then w ω • (∑ q, X q u) else 0 := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = ω <;> simp [hu]
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp [hf]
omit [DecidableEq d] in
private theorem component_gain_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (J : Matrix d d ℂ) (ω : ℝ) :
    let B := sectorComponent E P J ω
    Bᴴ * X * B = ∑ u, if E k - E u = ω then P u * (Jᴴ * X * J) * P u else 0 := by
  intro B
  have heq : Bᴴ * X * B = (P k * B)ᴴ * X * (P k * B) := by
    rw [Matrix.conjTranspose_mul, hstar, mul_assoc Bᴴ (P k) X, hL,
      ← mul_assoc (Bᴴ * X) (P k) B, mul_assoc Bᴴ X (P k), hR]
  rw [heq]
  change (P k * sectorComponent E P J ω)ᴴ * X * (P k * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E k - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (v : ι) : E k - E v = ω ↔ v = u := by
      constructor
      · intro hv
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, ← mul_assoc X (P k), hR, hL]
  · push Not at hex
    simp [hex]
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Matrix Finset
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix NormedSpace Sl2StarRep
open scoped Matrix.Norms.Operator in
theorem deriv_rotation {d : Type*} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ)
    (hA : Aᴴ = -A) :
    HasDerivAt (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ) (spinAdjoint A X) 0 := by
  have he (B : Matrix d d ℂ) : HasDerivAt (fun t : ℝ ↦ exp (t • B)) B 0 := by
    have h := hasDerivAt_exp_smul_const B (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at h
    exact h
  have hd := (he A).mul_const X |>.mul (he (-A))
  have hf : (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ) =
      (fun t : ℝ ↦ exp (t • A) * X) * (fun t : ℝ ↦ exp (t • (-A))) := by
    funext t
    simp only [Pi.mul_apply, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      star_trivial, hA]
  rw [hf]
  simp only [smul_neg, zero_smul, neg_zero, exp_zero, mul_one, one_mul, mul_neg] at hd
  simp only [smul_neg, spinAdjoint_apply, sub_eq_add_neg]
  exact hd
open scoped Matrix.Norms.Operator in
theorem rotation_covariant_adjointAxis (n : ℕ+)
    (L : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hc : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
      φ (L X) = L (φ X))
    (a : Fin 3) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    L (adjointAxis n a X) = adjointAxis n a (L X) := by
  let A := (-Complex.I) • collectiveSpin n a
  have hA : Aᴴ = -A := by simp [A, (collectiveSpin_isHermitian n a).eq]
  have he := deriv_rotation A X hA
  let T := (L.restrictScalars ℝ).toContinuousLinearMap
  have hh := T.hasFDerivAt.comp_hasDerivAt 0 he
  have hf : (T ∘ (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ)) =
      fun t : ℝ ↦ exp (t • A) * L X * (exp (t • A))ᴴ := by
    funext t
    have h := hc
      ⟨(axisRotation a t).val,
        Matrix.specialUnitaryGroup_le_unitaryGroup (axisRotation a t).property⟩ X
    change L (exp (t • ((-Complex.I) • collectiveSpin n a)) * X *
      (exp (t • ((-Complex.I) • collectiveSpin n a)))ᴴ) = _
    rw [← collective_axis n a t]
    let U := (collectiveSU2 n (axisRotation a t)).val
    change U * L X * Uᴴ = L (U * X * Uᴴ) at h
    exact h.symm
  rw [hf] at hh
  have hz := hh.unique (deriv_rotation A (L X) hA)
  change L (spinAdjoint A X) = spinAdjoint A (L X) at hz
  simp only [A, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, map_smul] at hz
  exact (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)) hz
end Papers.arxiv_2607_21798
end
end
section
open Matrix Papers.arxiv_2607_21798
open scoped ComplexOrder
namespace PhaseDiagram.ColdHeat
theorem eq_zero_of_trace_adjoint_comp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A : Module.End ℂ V)
    (h : LinearMap.trace ℂ V (A.adjoint ∘ₗ A) = 0) : A = 0 := by
  classical
  let b := stdOrthonormalBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis,
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    LinearMap.toMatrix_adjoint b b] at h
  exact (LinearMap.toMatrix b.toBasis b.toBasis).map_eq_zero_iff.mp
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
theorem restrict_adjoint_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (S : Submodule ℂ V) (A : Module.End ℂ V)
    (hA : ∀ x ∈ S, A x ∈ S) (hAdj : ∀ x ∈ S, A.adjoint x ∈ S) :
    A.adjoint.restrict hAdj = (A.restrict hA).adjoint := by
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  exact LinearMap.adjoint_inner_left A y.val x.val
theorem zero_on_sector_of_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (S : Submodule ℂ V) (A : Module.End ℂ V)
    (hA : ∀ x ∈ S, A x ∈ S) (hAdj : ∀ x ∈ S, A.adjoint x ∈ S)
    (h : LinearMap.trace ℂ S ((A.adjoint ∘ₗ A).restrict (fun x hx => hAdj _ (hA x hx))) = 0) :
    ∀ x ∈ S, A x = 0 := by
  change LinearMap.trace ℂ S (A.adjoint.restrict hAdj ∘ₗ A.restrict hA) = 0 at h
  rw [restrict_adjoint_eq S A hA hAdj] at h
  have hz := eq_zero_of_trace_adjoint_comp (A.restrict hA) h
  intro x hx
  exact congrArg Subtype.val (LinearMap.congr_fun hz ⟨x,hx⟩)
theorem rotation_covariant_ladders (n : ℕ+)
    (L : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hc : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
      φ (L X) = L (φ X)) :
    L ∘ₗ adjointAxis n 2 = adjointAxis n 2 ∘ₗ L ∧
    L ∘ₗ (adjointAxis n 0 + Complex.I • adjointAxis n 1) =
      (adjointAxis n 0 + Complex.I • adjointAxis n 1) ∘ₗ L ∧
    L ∘ₗ (adjointAxis n 0 - Complex.I • adjointAxis n 1) =
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) ∘ₗ L := by
  have axis := rotation_covariant_adjointAxis n L hc
  exact ⟨LinearMap.ext (axis 2),
    LinearMap.ext (fun X => by simp only [LinearMap.comp_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul,axis]),
    LinearMap.ext (fun X => by simp only [LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,map_sub,map_smul,axis])⟩
open scoped InnerProductSpace ObservableHilbert
theorem covariance_adjoint_of_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (e : V ≃ₗ[ℂ] V)
    (ie : ∀ x y, ⟪e x,e y⟫_ℂ = ⟪x,y⟫_ℂ) (A : Module.End ℂ V)
    (hc : ∀ x, e (A x) = A (e x)) (x : V) : e (A.adjoint x) = A.adjoint (e x) := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [ie, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, ← hc, ie]
theorem rotation_covariant_discrepancy_adjoint (n : ℕ)
    (A : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (c : ℂ)
    (hc : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) X,
      let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
      φ (A X) = A (φ X)) (U : Matrix.unitaryGroup (Fin 2) ℂ) (X) :
    let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
    let D := A - c • LinearMap.id
    φ (D.adjoint X) = D.adjoint (φ X) := by
  let W := collectiveUnitary n U
  let φ := Unitary.conjStarAlgAut ℂ _ W
  have trace_eq (B) : (φ B).trace = B.trace := by
    change (W.val * B * W.valᴴ).trace = B.trace
    have hu : W.valᴴ * W.val = 1 := W.property.1
    rw [Matrix.trace_mul_cycle,hu,one_mul]
  have hi (B C) : ⟪φ B,φ C⟫_ℂ = ⟪B,C⟫_ℂ := by
    change ((φ C) * 1 * (φ B)ᴴ).trace = (C * 1 * Bᴴ).trace
    have hs : (φ B)ᴴ = φ Bᴴ := (map_star φ B).symm
    rw [mul_one,mul_one,hs,← map_mul,trace_eq]
  apply covariance_adjoint_of_inner φ.toAlgEquiv.toLinearEquiv hi
  intro Y
  change φ (A Y - c • Y) = A (φ Y) - c • φ Y
  rw [map_sub,map_smul,hc U Y]
open Sl2StarRep Sl2StarRep.IsSl2StarRep
section Spin
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {Sz Sp Sm : Module.End ℂ V}
theorem adjoint_commutes_ladders (h : IsSl2StarRep Sz Sp Sm) (A : Module.End ℂ V)
    (hz : A ∘ₗ Sz = Sz ∘ₗ A) (hp : A ∘ₗ Sp = Sp ∘ₗ A) (hm : A ∘ₗ Sm = Sm ∘ₗ A) :
    A.adjoint ∘ₗ Sz = Sz ∘ₗ A.adjoint ∧ A.adjoint ∘ₗ Sp = Sp ∘ₗ A.adjoint ∧
      A.adjoint ∘ₗ Sm = Sm ∘ₗ A.adjoint := by
  have z : Sz = Sz.adjoint := (LinearMap.eq_adjoint_iff _ _).mpr h.sz_isSymmetric
  have p : Sp = Sm.adjoint := (LinearMap.eq_adjoint_iff _ _).mpr h.sp_adjoint_sm
  have m : Sm = Sp.adjoint := (LinearMap.eq_adjoint_iff _ _).mpr h.sm_adjoint_sp
  have rev (X : Module.End ℂ V) (hx : A ∘ₗ X = X ∘ₗ A) :
      A.adjoint ∘ₗ X.adjoint = X.adjoint ∘ₗ A.adjoint := by
    simpa only [LinearMap.adjoint_comp] using congrArg (fun B : Module.End ℂ V => B.adjoint) hx.symm
  exact ⟨by simpa only [← z] using rev Sz hz, by simpa only [← p] using rev Sm hm,
    by simpa only [← m] using rev Sp hp⟩
omit [FiniteDimensional ℂ V] in
theorem maps_rank_of_commutes {A : Module.End ℂ V} (hz : A ∘ₗ Sz = Sz ∘ₗ A)
    (hp : A ∘ₗ Sp = Sp ∘ₗ A) (hm : A ∘ₗ Sm = Sm ∘ₗ A) (d : ℕ) :
    ∀ x ∈ casimirSector Sz Sp Sm d, A x ∈ casimirSector Sz Sp Sm d := by
  intro x hx
  have eq := LinearMap.congr_fun (comm_casimirOp_of_comm hz hp hm) x
  apply mem_casimirSector_iff.mpr
  change A (casimirOp Sz Sp Sm x) = casimirOp Sz Sp Sm (A x) at eq
  rw [← eq, mem_casimirSector_iff.mp hx, map_smul]
theorem eq_scalar_on_rank_of_trace (h : IsSl2StarRep Sz Sp Sm) (d : ℕ)
    (A : Module.End ℂ V) (c : ℂ) (hz : A ∘ₗ Sz = Sz ∘ₗ A)
    (hp : A ∘ₗ Sp = Sp ∘ₗ A) (hm : A ∘ₗ Sm = Sm ∘ₗ A)
    (testSet : Module.End ℂ V → Prop) (hDTest : testSet (A - c • LinearMap.id).adjoint)
    (test : ∀ (E : Module.End ℂ V) (_ : testSet E) (ez : E ∘ₗ Sz = Sz ∘ₗ E)
      (ep : E ∘ₗ Sp = Sp ∘ₗ E) (em : E ∘ₗ Sm = Sm ∘ₗ E),
      let S := casimirSector Sz Sp Sm d
      let T := E.restrict (maps_rank_of_commutes ez ep em d)
      LinearMap.trace ℂ S (T ∘ₗ A.restrict (maps_rank_of_commutes hz hp hm d)) =
        c * LinearMap.trace ℂ S T) :
    ∀ x ∈ casimirSector Sz Sp Sm d, A x = c • x := by
  let S := casimirSector Sz Sp Sm d
  let D := A - c • LinearMap.id
  have comm (B : Module.End ℂ V) (hb : A ∘ₗ B = B ∘ₗ A) : D ∘ₗ B = B ∘ₗ D := by
    simp only [D,LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,LinearMap.comp_smul,
      LinearMap.id_comp,LinearMap.comp_id,hb]
  obtain ⟨ez, ep, em⟩ := adjoint_commutes_ladders h D (comm _ hz) (comm _ hp) (comm _ hm)
  let eS := maps_rank_of_commutes ez ep em d
  let aS := maps_rank_of_commutes hz hp hm d
  let dS := maps_rank_of_commutes (comm _ hz) (comm _ hp) (comm _ hm) d
  let E := D.adjoint.restrict eS
  have eq := test D.adjoint hDTest ez ep em
  change LinearMap.trace ℂ S (E ∘ₗ A.restrict aS) = c * LinearMap.trace ℂ S E at eq
  have delta : D.restrict dS = A.restrict aS - c • LinearMap.id := rfl
  have vanish : LinearMap.trace ℂ S (E ∘ₗ D.restrict dS) = 0 := by
    rw [delta,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,map_sub,map_smul,
      smul_eq_mul,eq,sub_self]
  intro x hx
  exact sub_eq_zero.mp (zero_on_sector_of_trace S D dS eS vanish x hx)
end Spin
end PhaseDiagram.ColdHeat
end
section
open Matrix Sl2StarRep Papers.arxiv_2607_21798
namespace PhaseDiagram.ColdHeat
def physicalRotationTest (n : ℕ) (E : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
    let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
    φ (E X) = E (φ X)
open scoped Papers.arxiv_2607_21798.ObservableHilbert in
theorem physical_rank_of_axial_pairing (n : ℕ+) (ℓ j : ℕ)
    (A L : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hc : physicalRotationTest n A)
    (w : ∀ q X, X ∈ axialMagneticSpace n (2*j) q → L X = axialMoment ℓ q • X)
    (twirl : ∀ (E : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)),
      physicalRotationTest n E →
      ∀ (hE : ∀ X ∈ physicalAngularSector n j, E X ∈ physicalAngularSector n j)
        (hA : ∀ X ∈ physicalAngularSector n j, A X ∈ physicalAngularSector n j)
        (hL : ∀ X ∈ physicalAngularSector n j, L X ∈ physicalAngularSector n j),
      LinearMap.trace ℂ _ ((E.restrict hE) ∘ₗ A.restrict hA) =
        ((2*ℓ+1:ℕ):ℂ) * LinearMap.trace ℂ _ ((E.restrict hE) ∘ₗ L.restrict hL))
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hX : X ∈ physicalAngularSector n j) :
    A X = if ℓ=j then X else 0 := by
  let c : ℂ := if ℓ=j then 1 else 0
  obtain ⟨hz,hp,hm⟩ := rotation_covariant_ladders n A hc
  have scalar := eq_scalar_on_rank_of_trace (observableSl2StarRep n) (2*j) A c hz hp hm
    (physicalRotationTest n) (rotation_covariant_discrepancy_adjoint n A c hc)
  have hsel : A X = c • X := by
    refine scalar ?_ X hX
    intro E hi ez ep em
    let hE := spin_commutant_preserves ez ep em (2*j)
    let hA := spin_commutant_preserves hz hp hm (2*j)
    let hL := magnetic_scalars_preserve (observableSl2StarRep n) L (2*j) _ w
    have htw := twirl E hi hE hA hL
    have hpair := axial_rank_trace_pairing (observableSl2StarRep n) ℓ j E L ez ep em w
    apply htw.trans
    apply hpair.trans
    by_cases he : ℓ=j <;> simp [he,c]
  by_cases heq : ℓ=j <;> simpa [heq,c] using hsel
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs Sl2StarRep Papers.arxiv_2607_21798
namespace PhaseDiagram.ColdHeat
open scoped Matrix.Norms.L2Operator
private theorem physicalAxialRank_covariant (n ℓ : ℕ) :
    physicalRotationTest n (physicalAxialRank n ℓ).toLinearMap := by
  intro U X
  exact DFunLike.congr_fun (axialRankOperator_commute (qubitAdjoint n) (continuous_qubitAdjoint n)
    qubitAxialCircle ℓ U).eq X
private noncomputable def physicalFourier (n ℓ : ℕ) : Module.End ℂ (Op n) :=
  (axialFourierOperator (qubitAdjoint n) qubitAxialCircle ℓ).toLinearMap
private theorem physicalFourier_weight (n ℓ d : ℕ) (q : ℤ) (X : Op n)
    (hX : X ∈ axialMagneticSpace n d q) : physicalFourier n ℓ X = axialMoment ℓ q • X :=
  axialFourierOperator_weight (qubitAdjoint n) (continuous_qubitAdjoint n) qubitAxialCircle ℓ q X
    (fun t => axialRotation_magnetic n d q t X hX)
private theorem physical_trace_twirl (n ℓ j : ℕ) (E : Module.End ℂ (Op n)) (hi : physicalRotationTest n E)
    (hE : ∀ X ∈ physicalAngularSector n j, E X ∈ physicalAngularSector n j)
    (hA : ∀ X ∈ physicalAngularSector n j, physicalAxialRank n ℓ X ∈ physicalAngularSector n j)
    (hL : ∀ X ∈ physicalAngularSector n j, physicalFourier n ℓ X ∈ physicalAngularSector n j) :
    LinearMap.trace ℂ _ ((E.restrict hE) ∘ₗ (physicalAxialRank n ℓ).toLinearMap.restrict hA) =
      ((2*ℓ+1:ℕ):ℂ) * LinearMap.trace ℂ _ ((E.restrict hE) ∘ₗ (physicalFourier n ℓ).restrict hL) :=
  restricted_axial_trace (qubitAdjoint n) (continuous_qubitAdjoint n) qubitAxialCircle ℓ
    (physicalAngularSector n j) (physicalAngularSector_rotates n j) hA hL E hE
    (fun g x => (hi g x).symm)
end PhaseDiagram.ColdHeat
open scoped Papers.arxiv_2607_21798.ObservableHilbert
namespace PhaseDiagram.ColdHeat
theorem physicalAxialRank_on_sector (n : ℕ+) (ℓ j : ℕ) (X : Op n) (hX : X ∈ physicalAngularSector n j) :
    physicalAxialRank n ℓ X = if ℓ=j then X else 0 := by
  exact physical_rank_of_axial_pairing n ℓ j (physicalAxialRank n ℓ).toLinearMap (physicalFourier n ℓ)
    (physicalAxialRank_covariant n ℓ) (physicalFourier_weight n ℓ (2*j))
    (physical_trace_twirl n ℓ j) X hX
theorem physicalAxialRank_component (n : ℕ+) (j : Fin (n+1)) (X : Op n) (p : Fin (n+1) → Op n)
    (hX : (∑ k,p k) = X) (hp : ∀ k, p k ∈ rotationalRankSpace n k.val) :
    physicalAxialRank n j.val X = p j :=
  physical_component_of_selection j (physicalAxialRank n j.val).toLinearMap
    (fun k Y hY => physicalAxialRank_on_sector n j.val k.val Y hY) X p hX hp
end PhaseDiagram.ColdHeat
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
end HeisenbergPort
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]
end HeisenbergPort
end
section
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
end PhaseDiagram
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]
theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all
private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesMissionPort
end
section
namespace DaviesPort.Twirl
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
local notation "BitObs[" n "]" => Op n
noncomputable abbrev siteSpin {n : ℕ} (a : Fin 3) (i : Fin n) := spinAt i a
noncomputable def collectiveSpin (n : ℕ) (a : Fin 3) := ∑ i : Fin n, siteSpin a i
end DaviesPort.Twirl
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator
end DaviesPort
end
section
namespace DaviesPort.Twirl
open Matrix MFHeisGibbs DaviesMFHeis
local notation "BitObs[" n "]" => Op n
end DaviesPort.Twirl
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
end DaviesPort.Spin
end
section
namespace DaviesPort.Radial
open DaviesPort.Twirl DaviesMFHeis MFHeisGibbs Sl2StarRep Papers.arxiv_2607_21798
local notation "BitObs[" n "]" => Op n
end DaviesPort.Radial
end
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
end DaviesMissionPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
private theorem variance_PhysicalMoment_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hzx hyz
end DaviesPort
end
section
open Papers.arxiv_2607_21798
namespace DaviesPort
end DaviesPort
end
section
namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Matrix Papers.arxiv_2607_21798
noncomputable def gridSpin (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
theorem gridSpin_eq (n : ℕ+) (u : SpinLevel n) :
    gridSpin n u = (n : ℝ) / 2 - u := by
  have h : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  unfold gridSpin
  linarith
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
end DaviesMissionPort
end
section
namespace DaviesPort.Radial
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
end DaviesPort.Radial
end
section
namespace DaviesPort.Radial
open DaviesPort.Twirl DaviesMFHeis MFHeisGibbs Papers.arxiv_2607_21798 Matrix
end DaviesPort.Radial
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
end DaviesPort.SpinSymmetry
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram
private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl
private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
private theorem physical_projection (e : ℝ) : specProj (Hn_isHermitian n) e = PaperLib.Matrix.eigenspaceProj (Hn n) e := by
  rw [HeisenbergPort.specProj_cfc]
  rfl
theorem ground_projection_hermitian (n : ℕ) : (groundProj n).IsHermitian := by
  rw [groundProj, physical_projection]
  exact PaperLib.Matrix.isHermitian_eigenspaceProj _ _
end PhaseDiagram
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
end DaviesPort.ScalarSector
end
section
namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder
@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem variational_RankSpectrum_adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
end DaviesMissionPort
end
section
namespace DaviesPort.ScalarSector
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis DaviesMissionPort Papers.arxiv_2607_21798
open scoped DaviesMissionPort.ObservableHilbert
end DaviesPort.ScalarSector
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
open scoped ComplexOrder
end DaviesPort.ScalarSector
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
variable {N : ℕ}
noncomputable def pathGeneratorNorm (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  univ.sup' univ_nonempty fun u ↦ ∑ v, |L u v|
noncomputable def pathPrefixConductance [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i : Fin N ↦
    p i.castSucc * L i.succ i.castSucc /
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
private theorem path_energy_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (p i.castSucc * L i.succ i.castSucc) * (f i.succ - f i.castSucc) ^ 2) =
      -(∑ u, p u * f u * ∑ v, L v u * f v) := by
  have hinc (u) : (∑ v, L v u * f v) = ∑ v, L v u * (f v - f u) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcol, zero_mul, sub_zero]
  simp_rw [hinc, mul_sum]
  let T (u v) := p u * f u * (L v u * (f v - f u))
  have hed := path_sum_adjacent T (by
    intro u v h₁ h₂
    by_cases he : u = v
    · simp [T, he]
    · simp [T, hband u v he h₁ h₂])
  change _ = -(∑ u, ∑ v, T u v)
  rw [hed, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [T]
  linear_combination f i.succ * (f i.succ - f i.castSucc) * hrev i.castSucc i.succ
private theorem path_degree_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (u : Fin (N + 1)) :
    (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then p i.castSucc * L i.succ i.castSucc else 0) =
      p u * (-L u u) := by
  let T (a b) := if u = a ∧ a ≠ b then p a * L b a else 0
  have hedge := path_sum_adjacent T (by
    intro a b h₁ h₂
    by_cases e : a = b
    · simp [T, e]
    · simp [T, hband a b e h₁ h₂])
  have hrow (a) : (∑ b, T a b) = (if u = a then p a * (-L a a) else 0) := by
    by_cases h : u = a
    · have hsplit (b) : L b a = (if a ≠ b then L b a else 0) + (if a = b then L b a else 0) := by
        by_cases e : a = b <;> simp [e]
      have hsum := sum_congr (s₁ := univ) rfl (fun b _ ↦ hsplit b)
      simp only [sum_add_distrib, hcol, sum_ite_eq, mem_univ, ite_true] at hsum
      have hneg : (∑ b, if a ≠ b then L b a else 0) = -L a a := by linarith only [hsum]
      rw [← hneg, mul_sum]
      simp [T, h, mul_ite]
    · simp [T, h]
  simp only [hrow, sum_ite_eq, mem_univ, ite_true] at hedge
  rw [← sum_add_distrib] at hedge
  rw [hedge]
  apply sum_congr rfl
  intro i _
  have hlr : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
  simp only [T, hrev i.succ i.castSucc]
  by_cases he : u = i.castSucc <;> by_cases he' : u = i.succ <;> simp_all
theorem pathGenerator_poincare [NeZero N] (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    pathPrefixConductance L p ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * pathGeneratorNorm L * (-(∑ u, p u * f u * ∑ v, L v u * f v)) := by
  let c (i : Fin N) := p i.castSucc * L i.succ i.castSucc
  let t (i : Fin N) := min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
  let Φ := pathPrefixConductance L p
  let B := pathGeneratorNorm L
  have hc (i : Fin N) : 0 ≤ c i := mul_nonneg (hp _).le (hoff _ _ (ne_of_lt Fin.castSucc_lt_succ))
  have ht (i : Fin N) : 0 < t i := lt_min
    (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
    (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
  have hΦ : 0 ≤ Φ := le_inf' _ _ (fun i _ ↦ div_nonneg (hc i) (ht i).le)
  have hcut (i) : Φ * t i ≤ c i := (le_div_iff₀ (ht i)).mp
    (inf'_le (fun j : Fin N ↦ c j / t j) (mem_univ i))
  have hnormB (u) : -L u u ≤ B := calc
    _ ≤ |L u u| := neg_le_abs _
    _ ≤ ∑ v, |L u v| := single_le_sum (fun v _ ↦ abs_nonneg (L u v)) (mem_univ u)
    _ ≤ _ := le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ u)
  have hB : 0 ≤ B := (sum_nonneg (s := univ) (fun v _ ↦ abs_nonneg (L 0 v))).trans
    (le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ 0))
  have hCheeg := path_dirichlet_cheeger p c (fun u ↦ (hp u).le) hnorm hc hΦ hB hcut
    (fun u ↦ (path_degree_eq hcol hband hrev u).le.trans
      ((mul_le_mul_of_nonneg_left (hnormB u) (hp u).le).trans_eq (mul_comm ..))) f
  have henergy := path_energy_eq hcol hband hrev f
  rw [← henergy]
  exact hCheeg
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Finset
theorem pathGenerator_complex_bound {N : ℕ} [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v)
    (μ : ℂ) (hμ : μ ≠ 0) (x : Fin (N + 1) → ℂ) (hx : x ≠ 0)
    (he : ∀ u, ∑ v, (L u v : ℂ) * x v = μ * x u) :
    pathPrefixConductance L p ^ 2 / (2 * pathGeneratorNorm L) ≤ -μ.re := by
  classical
  let f (u) := x u / (p u : ℂ)
  have hpf (u) : (p u : ℂ) * f u = x u := mul_div_cancel₀ _ (by exact_mod_cast (hp u).ne')
  have hzero : ∑ u, x u = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hμ
    rw [mul_sum]
    simp_rw [← he, sum_comm (f := fun u v ↦ (L u v : ℂ) * x v), ← sum_mul,
      ← Complex.ofReal_sum, hcol, Complex.ofReal_zero, zero_mul, sum_const_zero]
  have center := hzero
  simp_rw [← hpf] at center
  have hR := congrArg Complex.re center
  have hI := congrArg Complex.im center
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hR
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at hI
  have back (u) : ∑ v, (L v u : ℂ) * f v = μ * f u := by
    have ht (v) : (L u v : ℂ) * x v = (p u : ℂ) * ((L v u : ℂ) * f v) := by
      rw [← hpf v, ← mul_assoc, ← mul_assoc, mul_comm (L u v : ℂ), ← Complex.ofReal_mul,
        ← hrev u v, Complex.ofReal_mul]
    have h := he u
    simp only [ht, ← mul_sum] at h
    rw [← hpf u, mul_left_comm] at h
    exact mul_left_cancel₀ (by exact_mod_cast (hp u).ne') h
  have br (u) := congrArg Complex.re (back u)
  have bi (u) := congrArg Complex.im (back u)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at br
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at bi
  let Q := fun (g : Fin (N+1) → ℝ) ↦ ∑ u, p u * g u ^ 2
  have obs := pathGenerator_poincare L p hp hnorm hcol hoff hband hrev
  have r := obs (fun u ↦ (f u).re)
  have i := obs (fun u ↦ (f u).im)
  simp only [hR, sub_zero, br] at r
  simp only [hI, sub_zero, bi] at i
  have energy :
      -(∑ u, p u * (f u).re * (μ.re * (f u).re - μ.im * (f u).im)) +
      -(∑ u, p u * (f u).im * (μ.re * (f u).im + μ.im * (f u).re)) =
      -μ.re * (Q (fun u ↦ (f u).re) + Q (fun u ↦ (f u).im)) := by
    simp only [Q, ← sum_neg_distrib, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have bound := add_le_add r i
  rw [← mul_add, ← mul_add, energy, ← mul_assoc] at bound
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  have hfu : f u ≠ 0 := div_ne_zero hu (by exact_mod_cast (hp u).ne')
  have hq : 0 < Q (fun v ↦ (f v).re) + Q (fun v ↦ (f v).im) := by
    simp only [Q, ← sum_add_distrib, ← mul_add]
    apply sum_pos' (fun v _ ↦ mul_nonneg (hp v).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨u, mem_univ _, mul_pos (hp u) ?_⟩
    simpa only [pow_two, Complex.normSq_apply] using Complex.normSq_pos.mpr hfu
  have hB : 0 < pathGeneratorNorm L := by
    by_contra! h
    have hz (a b) : L a b = 0 := by
      apply abs_nonpos_iff.mp
      exact (single_le_sum (fun j _ ↦ abs_nonneg (L a j)) (mem_univ b)).trans
        ((le_sup' (fun z ↦ ∑ j, |L z j|) (mem_univ a)).trans h)
    have hc := he u
    simp only [hz, Complex.ofReal_zero, zero_mul, sum_const_zero] at hc
    exact (mul_ne_zero hμ hu) hc.symm
  exact (div_le_iff₀ (mul_pos two_pos hB)).mpr
    ((le_of_mul_le_mul_right bound hq).trans_eq (mul_comm ..))
end Papers.arxiv_2607_21798
end
section
open Finset Papers.arxiv_2607_21798
namespace DaviesPort
private theorem adjacent_sum_le {N : ℕ} (u : Fin (N + 1)) (f : Fin (N + 1) → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ v, f v ≤ B)
    (hzero : ∀ v, v.val ≠ u.val + 1 → u.val ≠ v.val + 1 → f v = 0) : ∑ v, f v ≤ 2 * B := by
  have step (P : Fin (N + 1) → Prop) [DecidablePred P]
      (hq : ∀ j k, P j → P k → j = k) : (∑ v, if P v then f v else 0) ≤ B := by
    by_cases hw : ∃ j, P j
    · obtain ⟨j, hj⟩ := hw
      rw [sum_eq_single j]
      · simpa [hj] using hb j
      · intro b _ hne
        simp [show ¬P b from fun hh ↦ hne (hq b j hh hj)]
      · simp
    · push Not at hw
      simpa [hw] using hB
  have hs (v) : f v = (if v.val = u.val + 1 then f v else 0) +
      (if u.val = v.val + 1 then f v else 0) := by
    split_ifs with h₁ h₂ <;> first | omega | simp_all
  rw [sum_congr rfl (fun v _ ↦ hs v), sum_add_distrib]
  have h₁ := step (fun v ↦ v.val = u.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  have h₂ := step (fun v ↦ u.val = v.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  linarith
private theorem spinRate_norm_le (n : ℕ+) (β : ℝ) :
    pathGeneratorNorm (Matrix.of (spinRate n β)) ≤ 4 * (n : ℝ) := by
  have hz (u v : SpinLevel n) (h : u.val ≠ v.val + 1) (h' : v.val ≠ u.val + 1) :
      spinJumpRate n β u v = 0 := by simp [spinJumpRate, h, h']
  have hinc (u : SpinLevel n) : (∑ v, spinJumpRate n β u v) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz u v h' h)
  have hdec (u : SpinLevel n) : (∑ v, spinJumpRate n β v u) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz v u h h')
  apply sup'_le
  intro u _
  calc
    ∑ v, |Matrix.of (spinRate n β) u v| ≤ ∑ v, (spinJumpRate n β u v +
        if u = v then ∑ w, spinJumpRate n β w u else 0) := by
      apply sum_le_sum
      intro v _
      by_cases huv : u = v
      · subst v
        have h := abs_sub (spinJumpRate n β u u) (∑ w, spinJumpRate n β w u)
        simpa [spinRate, abs_of_nonneg (spinJumpRate_nonneg ..),
          abs_of_nonneg (sum_nonneg (fun w _ ↦ spinJumpRate_nonneg n β w u))] using h
      · simp [spinRate, huv, abs_of_nonneg (spinJumpRate_nonneg ..)]
    _ ≤ _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]; linarith [hinc u, hdec u]
theorem spinRate_complex_eigenvalue_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (μ : ℂ), μ ≠ 0 → ∀ x : SpinLevel n → ℂ, x ≠ 0 →
    (∀ u, ∑ v, (spinRate n β u v : ℂ) * x v = μ * x u) →
      c * (if β = 2 then (Real.sqrt n)⁻¹ else 1) ≤ -μ.re := by
  obtain ⟨a, ha, hcut⟩ := spinEdgeCapacity_lower hβ
  refine ⟨a ^ 2 / 8, by positivity, fun n μ hμ x hx he ↦ ?_⟩
  by_cases hn : (n : ℕ) / 2 = 0
  · have hz (v u : SpinLevel n) : spinJumpRate n β v u = 0 := by
      have huv := u.isLt
      have hvu := v.isLt
      simp [spinJumpRate, show u.val ≠ v.val + 1 by omega, show v.val ≠ u.val + 1 by omega]
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    have h := he u
    simp [spinRate, hz] at h
    exact (h.elim hμ hu).elim
  let : NeZero ((n : ℕ) / 2) := ⟨hn⟩
  let L := Matrix.of (spinRate n β)
  let p := spinProbability n β
  have hp : ∀ u, 0 < p u := fun _ ↦ spinProbability_pos ..
  have hΦ : a * n / spinCDFWidth n β 1 ≤ pathPrefixConductance L p := by
    apply le_inf'
    intro i _
    have ht : 0 < min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := lt_min
      (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
      (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
    exact (le_div_iff₀ ht).mpr (hcut n i)
  have hl := pathGenerator_complex_bound L p hp (spinProbability_sum ..) (spinRate_column_sum n β)
    (fun u v h ↦ by simp [L, spinRate, h.symm, spinJumpRate_nonneg])
    (fun u v h h₁ h₂ ↦ by simp [L, spinRate, spinJumpRate, h.symm, h₁, h₂])
    (spinProbability_detailed_balance n β) μ hμ x hx he
  have hnorm : 0 < pathGeneratorNorm L := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    by_contra! h
    have hz (i j) : L i j = 0 := abs_nonpos_iff.mp <|
      (single_le_sum (fun v _ ↦ abs_nonneg (L i v)) (mem_univ j)).trans
        ((le_sup' (fun z ↦ ∑ v, |L z v|) (mem_univ i)).trans h)
    have he' : ∑ v, (L u v : ℂ) * x v = μ * x u := he u
    simp [hz] at he'
    exact he'.elim hμ hu
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hw : 0 < spinCDFWidth n β 1 := by unfold spinCDFWidth; positivity
  have hsq := pow_le_pow_left₀ (show 0 ≤ a * (n : ℝ) / spinCDFWidth n β 1 by positivity) hΦ 2
  have hbd : (a * n / spinCDFWidth n β 1) ^ 2 / (8 * (n : ℝ)) ≤ -μ.re := by
    apply le_trans _ hl
    exact div_le_div₀ (sq_nonneg _) hsq (mul_pos two_pos hnorm)
      (by linarith [spinRate_norm_le n β] : 2 * pathGeneratorNorm L ≤ 8 * (n : ℝ))
  have hs : (spinCDFWidth n β 1) ^ 2 = (n : ℝ) * (if β = 2 then Real.sqrt n else 1) := by
    unfold spinCDFWidth
    split_ifs <;> simp only [one_mul, mul_one]
    · rw [← Real.rpow_mul_natCast hnpos.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hnpos.ne']
      ring
    · rw [← Real.rpow_mul_natCast hnpos.le]
      norm_num
  convert hbd using 1
  rw [div_pow, hs]
  split_ifs <;> field_simp
end DaviesPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable def spinLabelEquiv (n : ℕ+) : SpinLevel n ≃ spins n := by
  classical
  let e (u : SpinLevel n) : spins n := ⟨gridSpin n u,
    Finset.mem_image.mpr ⟨u.val, Finset.mem_range.mpr u.isLt, (gridSpin_eq n u).symm⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    change gridSpin n i = gridSpin n j at he
    simp only [gridSpin_eq, sub_right_inj] at he
    apply Fin.ext
    exact_mod_cast he
  · intro s
    obtain ⟨k, hk, hks⟩ := Finset.mem_image.mp s.property
    refine ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext ?_⟩
    change gridSpin _ _ = _
    exact (gridSpin_eq _ _).trans hks
@[simp] theorem spinLabelEquiv_apply (n : ℕ+) (u : SpinLevel n) :
    (spinLabelEquiv n u : ℝ) = gridSpin n u := rfl
theorem physical_matGap_of_rates (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+),
      (∀ u v : SpinLevel n, Lcg β n (gridSpin n u) (gridSpin n v) = (spinRate n β u v : ℂ)) →
      ((c * (if β = 2 then (Real.sqrt (n : ℝ))⁻¹ else 1) : ℝ) : EReal) ≤ matGap (LcgMat β n) := by
  obtain ⟨c, hc, h⟩ := spinRate_complex_eigenvalue_lower hβ
  refine ⟨c, hc, fun n hL ↦ ?_⟩
  apply le_sInf
  rintro _ ⟨μ, ⟨⟨x, _, hx, he⟩, hμ⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let e := spinLabelEquiv n
  apply h n μ hμ (x ∘ e)
  · intro hz
    apply hx
    ext i
    obtain ⟨u, rfl⟩ := e.surjective i
    exact congrFun hz u
  · intro u
    have h' := congrFun he (e u)
    change (∑ v : spins n, Lcg β n (e u) v * x v) = μ * x (e u) at h'
    rw [← Equiv.sum_comp e (fun v ↦ Lcg β n (e u) v * x v)] at h'
    simpa only [e, spinLabelEquiv_apply, hL, Function.comp_apply] using h'
end DaviesPort
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
end DaviesPort.ScalarSector
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
end PhaseDiagram
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesMissionPort
open scoped InnerProductSpace MatrixOrder ComplexOrder
namespace PhaseDiagram.Casimir
variable {n : ℕ}
theorem cad_eq (n : ℕ) : Cad n = (-2 : ℂ) • Lsu2 n := by
  simp only [Cad, Lsu2, Finset.smul_sum, smul_smul, show (-2 : ℂ) * (-(1/2)) = 1 by norm_num,
    one_smul, pow_two, Module.End.mul_eq_comp, adL]
end PhaseDiagram.Casimir
open PhaseDiagram.Casimir
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdHeat
theorem superMatrix_apply {n : ℕ} (A : Module.End ℂ (Op n)) (X : Op n)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    ∑ q, superMatrix A p q * X q.1 q.2 = A X p.1 p.2 := by
  classical
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.sum_apply,Fintype.sum_prod_type,superMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one],map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
open scoped Matrix.Norms.Operator in
theorem schrodFlow_eigenmode {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ)
    (X : Op n) (c : ℂ) (hX : hsAdjoint L X = c • X) :
    schrodFlow L t X = Complex.exp ((t:ℂ)*c) • X := by
  classical
  let A := (t:ℂ) • superMatrix (hsAdjoint L)
  let P : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun p _ => X p.1 p.2
  have h : A * P = ((t:ℂ)*c) • P := by
    dsimp only [A]
    rw [Matrix.smul_mul]
    ext i j
    change (t:ℂ) * (∑ q, superMatrix (hsAdjoint L) i q * X q.1 q.2) =
      ((t:ℂ)*c) * X i.1 i.2
    rw [superMatrix_apply,hX,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have hc : SemiconjBy P (algebraMap ℂ _ ((t:ℂ)*c)) A := by
    rw [SemiconjBy,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,h]
  have he := hc.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,
    Matrix.mul_one,← Complex.exp_eq_exp_ℂ] at he
  ext i j
  exact congrFun₂ he (i,j) (i,j)
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdHeat
private theorem flatten_apply {n : ℕ} (L : Module.End ℂ (Op n)) (X : Op n) :
    (superMatrix L) *ᵥ (fun p => X p.1 p.2) = (fun p => L X p.1 p.2) := by
  funext p
  exact superMatrix_apply L X p
open scoped Matrix.Norms.Operator in
theorem schrodFlow_intertwine {n : ℕ} (L K P : Module.End ℂ (Op n))
    (h : ∀ X, hsAdjoint L (P X) = P (hsAdjoint K X)) (t : ℝ) (X : Op n) :
    schrodFlow L t (P X) = P (schrodFlow K t X) := by
  let U := superMatrix P
  let A := superMatrix (hsAdjoint L)
  let B := superMatrix (hsAdjoint K)
  have comm : A * U = U * B := by
    ext p q
    change (∑ j, A p j * (P (Matrix.single q.1 q.2 1)) j.1 j.2) =
      ∑ j, U p j * (hsAdjoint K (Matrix.single q.1 q.2 1)) j.1 j.2
    rw [show A = superMatrix (hsAdjoint L) by rfl,show U = superMatrix P by rfl,
      superMatrix_apply,superMatrix_apply,h]
  have ht : SemiconjBy U ((t:ℂ) • B) ((t:ℂ) • A) := by
    rw [SemiconjBy,Matrix.mul_smul,Matrix.smul_mul,comm]
  have expComm := congrArg (fun M => M *ᵥ (fun p => X p.1 p.2)) ht.exp_right.eq
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at expComm
  rw [show U = superMatrix P by rfl,flatten_apply] at expComm
  change (superMatrix P) *ᵥ (fun p => schrodFlow K t X p.1 p.2) = _ at expComm
  rw [flatten_apply] at expComm
  ext i j
  exact congrFun expComm.symm (i,j)
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
namespace PhaseDiagram
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
end PhaseDiagram
end
section
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry DaviesPort.TwirlCovariance
namespace PhaseDiagram
variable {n : ℕ}
end PhaseDiagram
end
section
namespace MFHeisGibbs
open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort
end MFHeisGibbs
end
section
open Matrix MFHeisGibbs DaviesPort.SpinSymmetry
namespace PhaseDiagram
variable {n : ℕ}
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
variable {n : ℕ}
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
end PhaseDiagram
end
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem eigenspaceProj_mul_eigenspaceProj_of_ne (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
end PaperLib.Matrix
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped InnerProductSpace
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩
theorem commuting_bohr_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ) (h : Commute H A) (ω : ℝ) :
    bohrComponent H hH ω A = if ω = 0 then A else 0 := by
  classical
  have hn {ν : ℝ} (hν : ν ≠ 0) : bohrComponent H hH ν A = 0 := by
    unfold bohrComponent sectorComponent
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · change (p.1 : ℝ) - p.2 = ν at hp
      have hne : (p.1 : ℝ) ≠ p.2 := by intro he; rw [he, sub_self] at hp; exact hν hp.symm
      rw [(PaperLib.Matrix.commute_eigenspaceProj_of_commute h _).eq, mul_assoc,
        PaperLib.Matrix.eigenspaceProj_mul_eigenspaceProj_of_ne H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMissionPort
namespace PhaseDiagram
variable {n : ℕ}
noncomputable def bohrFilterMap (n : ℕ) (h : ℝ → ℂ) : Module.End ℂ (Op n) :=
  ∑ w ∈ bohr n, h w • ∑ b ∈ specFinset (Hn_isHermitian n), ∑ a ∈ specFinset (Hn_isHermitian n),
    if b - a = w then conjMap (specProj (Hn_isHermitian n) b) (specProj (Hn_isHermitian n) a) else 0
theorem bohrFilterMap_apply (h : ℝ → ℂ) (X : Op n) :
    bohrFilterMap n h X = bohrFilter (Hn_isHermitian n) h X := by
  classical
  simp only [bohrFilterMap, bohrFilter, bohrComp, LinearMap.sum_apply, LinearMap.smul_apply, bohr]
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg (h w • ·)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
private theorem zero_mem (n : ℕ) : 0 ∈ bohr n := by
  let H := Hn_isHermitian n
  let e := H.eigenvalues (fun _ => false)
  have he : e ∈ specFinset H := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  exact Finset.mem_image.mpr ⟨(e,e),Finset.mem_product.mpr ⟨he,he⟩,sub_self _⟩
theorem sum_pauli (n : ℕ) (a : Fin 3) : ∑ i : Fin n, pauliAt i a = (2 : ℂ) • Stot n a := by
  simp [Stot, smul_smul]
theorem sum_filtered (n : ℕ) (a : Fin 3) (h : ℝ → ℂ) :
    ∑ i : Fin n, sigFilter h i a = (2 * h 0) • Stot n a := by
  classical
  change ∑ i : Fin n, bohrFilter (Hn_isHermitian n) h (pauliAt i a) = _
  simp_rw [← bohrFilterMap_apply]
  rw [← map_sum, sum_pauli, map_smul, bohrFilterMap_apply]
  have hc : Commute (Hn n) (Stot n a) := (DaviesPort.casimir_commutes n a).smul_left _
  simp only [bohrFilter, mission_bohr_component, commuting_bohr_eq _ _ _ hc]
  rw [Finset.sum_eq_single 0]
  · simp [smul_smul]
  · intro b _ hb; simp [hb]
  · exact fun h => (h (zero_mem n)).elim
private theorem heis_sum (t : ℝ) (F : Fin n → Op n) :
    ∑ i, heisEvol t (F i) = heisEvol t (∑ i, F i) := by
  simp [heisEvol, Finset.mul_sum, Finset.sum_mul]
open scoped Matrix.Norms.L2Operator in
theorem sum_evolved_Bjump (β t : ℝ) (f : ℝ → ℂ) (a : Fin 3) :
    ∑ i : Fin n, heisEvol t (Bjump β f i a) = (2 * f 0) • Stot n a := by
  rw [heis_sum]
  simp only [Bjump, sum_filtered, mul_zero, fTilde, zero_div, Real.exp_zero,
    Complex.ofReal_one, one_mul, heisEvol, Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  have hc : Commute (Stot n a) (Hn n) := ((DaviesPort.casimir_commutes n a).smul_left _).symm
  have h : Commute (Stot n a) ((-(Complex.I * (t : ℂ))) • Hn n) := hc.smul_right _
  let : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℂ _
  simpa only [neg_smul, neg_neg] using h.exp_neg_mul_mul_exp_eq_self
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
open scoped ComplexConjugate InnerProductSpace
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry
namespace PhaseDiagram
end PhaseDiagram
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Set Filter Asymptotics Bornology
open scoped Matrix.Norms.L2Operator Topology
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
open scoped Matrix.Norms.L2Operator
theorem norm_siteSpin {n : ℕ} (a : Fin 3) (i : Fin n) : ‖siteSpin a i‖ = 1 / 2 := by
  have hu : ‖sitePauli a i‖ = 1 := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · exact CStarRing.norm_coe_unitary (pauliSiteX i)
    · exact CStarRing.norm_coe_unitary (pauliSiteY i)
    · exact CStarRing.norm_coe_unitary (pauliSiteZ i)
  rw [siteSpin, norm_smul, hu]
  norm_num
end Papers.arxiv_2607_21798
end
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 HeisenbergPort
open scoped Matrix.Norms.L2Operator
namespace PhaseDiagram
noncomputable def coldMagnetization (n : ℕ+) : Op n :=
  ((2/(n : ℝ) : ℝ) : ℂ) • (groundProj n * Stot n 2 * groundProj n)
private theorem ground_star_projection (n : ℕ+) : IsStarProjection (groundProj n) := by
  refine ⟨?_,(ground_projection_hermitian n).isSelfAdjoint⟩
  change groundProj n * groundProj n = groundProj n
  change specProj _ _ * specProj _ _ = specProj _ _
  rw [HeisenbergPort.specProj_cfc]
  exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
theorem coldMagnetization_norm_le (n : ℕ+) : ‖coldMagnetization n‖ ≤ 1 := by
  have hS : ‖Stot n 2‖ ≤ (n:ℝ)/2 := by
    rw [Stot_eq_collectiveSpin]
    unfold collectiveSpin
    exact (norm_sum_le _ _).trans (by simp [norm_siteSpin]; ring_nf; rfl)
  have hP := (ground_star_projection n).norm_le
  have hns : ‖groundProj n * Stot n 2 * groundProj n‖ ≤ (n:ℝ)/2 := calc
    _ ≤ (‖groundProj n‖ * ‖Stot n 2‖) * ‖groundProj n‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1*((n:ℝ)/2))*1 := mul_le_mul (mul_le_mul hP hS (norm_nonneg _) zero_le_one)
      hP (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hn : 0 < (n:ℝ) := by positivity
  rw [coldMagnetization, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hns (by positivity)).trans (le_of_eq (by field_simp))
open scoped MatrixOrder ComplexOrder in
theorem coldMagnetization_order_bounds (n : ℕ+) :
    -(1 : Op n) ≤ coldMagnetization n ∧ coldMagnetization n ≤ 1 := by
  have herm : IsSelfAdjoint (coldMagnetization n) := by
    change (coldMagnetization n)ᴴ = _
    simp only [coldMagnetization, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Complex.star_def, Complex.conj_ofReal, (ground_projection_hermitian n).eq,
      (Stot_isHermitian n 2).eq, mul_assoc]
  have mono : algebraMap ℝ (Op n) ‖coldMagnetization n‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa only [one_smul] using
      smul_le_smul_of_nonneg_right (coldMagnetization_norm_le n) (zero_le_one : (0 : Op n) ≤ 1)
  exact ⟨(neg_le_neg mono).trans herm.neg_algebraMap_norm_le_self, herm.le_algebraMap_norm_self.trans mono⟩
end PhaseDiagram
end
section
namespace DaviesPort.TensorCoordinates
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
theorem casimir_eq (n : ℕ) : (-2 : ℂ) • Lsu2 n = observableCasimir n := by
  simp only [Lsu2, observableCasimir, Finset.smul_sum, smul_smul,
    Stot_eq_collectiveSpin, adL, spinAdjoint, pow_two]
  norm_num
  rfl
end DaviesPort.TensorCoordinates
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
end Papers.arxiv_2607_21798
end
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace PaperLib.Matrix
end PaperLib.Matrix
end
section
noncomputable section
open scoped ComplexConjugate Matrix
namespace Matrix
variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl
open scoped Matrix.Norms.Frobenius in
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
theorem re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = frobNormSqOf A := by
  change RCLike.re (∑ j, ∑ i, conj (A i j) * A i j) = ∑ i, ∑ j, ‖A i j‖ ^ 2
  rw [Finset.sum_comm (f := fun i j ↦ ‖A i j‖ ^ 2)]
  simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
@[simp]
theorem frobNormSqOf_conjTranspose (A : Matrix m n 𝕜) : frobNormSqOf Aᴴ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  simp [conjTranspose_apply]
@[simp]
theorem frobNormOf_conjTranspose (A : Matrix m n 𝕜) : frobNormOf Aᴴ = frobNormOf A := by
  simp [frobNormOf_def]
private theorem frobNormSqOf_eq_sum_col_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobNormSqOf_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
open scoped Matrix.Norms.L2Operator in
theorem frobNormOf_mul_le_l2OpNorm_mul [DecidableEq n] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ ‖A‖ * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_eq_sum_col_sq (A * B), frobNormSqOf_eq_sum_col_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol :
      WithLp.toLp 2 (fun i : m ↦ (A * B) i k) =
        (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k))) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hbound := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun j : n ↦ B j k))
  calc
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k)))‖ ^ 2
        ≤ (‖A‖ * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖ ^ 2 := mul_pow ..
open scoped Matrix.Norms.L2Operator in
theorem frobNormOf_mul_le_mul_l2OpNorm [DecidableEq l] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * ‖B‖ := by
  classical
  calc
    frobNormOf (A * B) = frobNormOf (A * B)ᴴ := (frobNormOf_conjTranspose _).symm
    _ = frobNormOf (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * frobNormOf Aᴴ := frobNormOf_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobNormOf A * ‖B‖ := by rw [l2_opNorm_conjTranspose, frobNormOf_conjTranspose, mul_comm]
end Matrix
end
end
section
open Matrix MFHeisGibbs
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
open scoped Matrix.Norms.L2Operator in
private theorem trace_norm_continuous {n : ℕ} : Continuous (WildeQIT.traceNorm (m := Fin n → Bool) (n := Fin n → Bool)) := by
  change Continuous (fun Y : Op n => (CFC.abs Y).trace.re)
  exact Complex.continuous_re.comp CFC.continuous_abs.matrix_trace
open scoped Matrix.Norms.Frobenius in
theorem cold_distance_bddAbove {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ) :
    BddAbove {r : ℝ | ∃ η : Op n, IsState η ∧
      r = (1/2)*WildeQIT.traceNorm (schrodFlow L t η - rhoInf n)} := by
  let F := fun B : Op n => (1/2 : ℝ)*WildeQIT.traceNorm (schrodFlow L t (Bᴴ*B) - rhoInf n)
  have flow : Continuous (schrodFlow L t) := by
    unfold schrodFlow
    fun_prop
  have cont : Continuous F := by
    apply continuous_const.mul
    apply trace_norm_continuous.comp
    exact (flow.comp (continuous_id.matrix_conjTranspose.mul continuous_id)).sub continuous_const
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Op n) 1).bddAbove_image cont.continuousOn
  refine ⟨M,?_⟩
  rintro r ⟨η,hη,rfl⟩
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hη.1.nonneg
  change η = Bᴴ*B at hB
  have normB : ‖B‖ = 1 := by
    rw [← Matrix.frobNormOf_eq_frobenius_norm, Matrix.frobNormOf_def,
      ← Matrix.re_trace_conjTranspose_mul_self, ← hB, hη.2]
    norm_num
  exact hM ⟨B, by simp [Metric.mem_closedBall, normB], by simp only [F,← hB]⟩
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
namespace ColdHeat
def PhysicalHeatDecay (n : ℕ+) : Prop :=
  ∀ (u : ℝ), (n:ℝ) ≤ u → ∀ (X : Op n), X.PosSemidef → X.trace = 1 →
    ∀ (p : Fin ((n:ℕ)+1) → Op n), (∑ j,p j) = X →
      (∀ j, p j ∈ rotationalRankSpace n j.val) →
      (1/2:ℝ)*WildeQIT.traceNorm (∑ j : Fin (n:ℕ),
        (Real.exp (-(j.val+1:ℝ)*(j.val+2)*u/(2*n)) : ℂ) • p j.succ) ≤ 4*Real.exp (-u/n)
end ColdHeat
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 WildeQIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace PhaseDiagram.ColdHeat
theorem physicalHeatDecay (n : ℕ+) : PhysicalHeatDecay n := by
  intro u hu X hpos htr p total ranks
  let f (k : ℕ) : Op n := if hk : k < (n:ℕ) then p (Fin.succ ⟨k,hk⟩) else 0
  have unit : traceNorm X = 1 := by
    change (CFC.abs X).trace.re = 1
    rw [CFC.abs_of_nonneg _ hpos.nonneg,htr,Complex.one_re]
  have bound (k : ℕ) (hk : k ∈ Finset.range (n:ℕ)) : traceNorm (f k) ≤ 2*(k+1:ℝ)+1 := by
    have hkn := Finset.mem_range.mp hk
    let j : Fin ((n:ℕ)+1) := (⟨k,hkn⟩ : Fin (n:ℕ)).succ
    have pos : 0 < j.val := Nat.succ_pos k
    have eq := physicalAxialRank_component n j X p total ranks
    have h := physicalAxialRank_traceNorm n j.val pos X
    rw [eq,unit,mul_one] at h
    simpa only [f,dif_pos hkn,j,Fin.val_succ,Nat.cast_add,Nat.cast_one] using h
  have h := traceNorm_heat_remainder (n:ℕ) n.pos u hu f bound
  rw [← Fin.sum_univ_eq_sum_range] at h
  have value (j : Fin (n:ℕ)) : f j.val = p j.succ := by
    dsimp only [f]
    rw [dif_pos j.isLt]
  simpa only [value] using h
end PhaseDiagram.ColdHeat
end
open Matrix MFHeisGibbs
theorem solution : ∀ (n : ℕ+) (u : ℝ), (n:ℝ) ≤ u → ∀ X : Op n, IsState X →
    ∀ p : Fin ((n:ℕ)+1) → Op n, (∑ j, p j) = X →
      (∀ j, Cad n (p j) = ((j.val:ℂ)*(j.val+1)) • p j) →
      (1/2:ℝ) * WildeQIT.traceNorm (∑ j : Fin (n:ℕ),
        (Real.exp (-(j.val+1:ℝ)*(j.val+2)*u/(2*n)) : ℂ) • p j.succ) ≤ 4*Real.exp (-u/n) := by
  intro n u hu X hX p total modes
  apply PhaseDiagram.ColdHeat.physicalHeatDecay n u hu X hX.1 hX.2 p total
  intro j
  apply Module.End.mem_eigenspace_iff.mpr
  rw [← DaviesPort.TensorCoordinates.casimir_eq, ← PhaseDiagram.Casimir.cad_eq, modes]
