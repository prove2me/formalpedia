-- Prove2me | solution 1 for GaussTesting.theorem_8_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:14:19.167054+00:00
-- url     : https://prove2.me/submissions/a9c887cb-02fa-4baa-bbf2-620b34a312d1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b8.hex_f7.Thm_GaussTesting_theorem_3_5
import Theorems.hex_ec.hex_1e.Thm_GaussTesting_theorem_3_6
import Theorems.hex_62.hex_cb.Thm_GaussTesting_lemma_8_3
import Definitions.hex_cd.hex_d2.Def_GaussTesting_Coh
import Definitions.hex_04.hex_d4.Def_GaussTesting_testCoh

open GaussTesting

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W31C

/-! ### Normalization of coherent states -/

lemma norm_sq_tsum {ι : Type*} (f : Ell2 ι) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp f
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  simpa [Real.rpow_two] using h

lemma hasSum_poisson (a : ℝ) :
    HasSum (fun m : ℕ => Real.exp (-a) * (a ^ m / (m.factorial : ℝ))) 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp a
  rw [← Real.exp_eq_exp_ℝ] at h
  have h' := h.mul_left (Real.exp (-a))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'

lemma hasSum_pi_prod (n : ℕ) : ∀ (f : Fin n → ℕ → ℝ), (∀ j m, 0 ≤ f j m) →
    ∀ (s : Fin n → ℝ), (∀ j, HasSum (f j) (s j)) →
    HasSum (fun x : Fin n → ℕ => ∏ j, f j (x j)) (∏ j, s j) := by
  induction n with
  | zero =>
    intro f _ s _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_single (default : Fin 0 → ℕ) (fun b hb => absurd (Subsingleton.elim b _) hb)
  | succ n ih =>
    intro f hf s hs
    have ih' := ih (fun (j : Fin n) => f (Fin.succ j)) (fun j m => hf _ _)
      (fun (j : Fin n) => s (Fin.succ j)) (fun j => hs _)
    have h0 := hs 0
    set g : (Fin n → ℕ) → ℝ := fun b => ∏ j : Fin n, f (Fin.succ j) (b j) with hg
    set f0 : ℕ → ℝ := fun m => f 0 m with hf0
    have hf0' : 0 ≤ f0 := Pi.le_def.mpr (fun m => hf 0 m)
    have hg' : 0 ≤ g := Pi.le_def.mpr (fun b => Finset.prod_nonneg (fun j _ => hf _ _))
    have hsumm : Summable (fun p : ℕ × (Fin n → ℕ) => f0 p.1 * g p.2) :=
      Summable.mul_of_nonneg h0.summable ih'.summable hf0' hg'
    have hprod : HasSum (fun p : ℕ × (Fin n → ℕ) => f0 p.1 * g p.2)
        (s 0 * ∏ j : Fin n, s (Fin.succ j)) := HasSum.mul h0 ih' hsumm
    rw [Fin.prod_univ_succ]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff]
    convert hprod using 1
    ext ⟨a, b⟩
    show ∏ j, f j (Fin.cons (α := fun _ : Fin (n + 1) => ℕ) a b j) = f0 a * g b
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hf0, hg]

lemma norm_cohCoeff_sq {n : ℕ} (α : Fin n → ℂ) (x : Fin n → ℕ) :
    ‖cohCoeff α x‖ ^ 2 =
      ∏ j, (Real.exp (-(‖α j‖ ^ 2)) * ((‖α j‖ ^ 2) ^ (x j) / ((x j).factorial : ℝ))) := by
  unfold cohCoeff
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul, ← pow_mul,
    mul_comm (x j) 2, pow_mul]
  rw [show ((2 : ℕ) : ℝ) * (-‖α j‖ ^ 2 / 2) = -‖α j‖ ^ 2 by push_cast; ring]
  ring

lemma hasSum_cohCoeff {n : ℕ} (α : Fin n → ℂ) : HasSum (fun x => ‖cohCoeff α x‖ ^ 2) 1 := by
  have h := hasSum_pi_prod n
    (fun j m => Real.exp (-(‖α j‖ ^ 2)) * ((‖α j‖ ^ 2) ^ m / (m.factorial : ℝ)))
    (fun j m => by positivity) (fun _ => 1) (fun j => hasSum_poisson _)
  simp only [Finset.prod_const_one] at h
  convert h using 1
  ext x; exact norm_cohCoeff_sq α x

/-- The coherent state `|α⟩` as an element of `ℓ²(ℕⁿ)`. -/
noncomputable def cohVec {n : ℕ} (α : Fin n → ℂ) : Ell2 (Fin n → ℕ) :=
  ⟨cohCoeff α, (memℓp_two_iff _).2 (hasSum_cohCoeff α).summable⟩

lemma cohVec_apply {n : ℕ} (α : Fin n → ℂ) (x : Fin n → ℕ) : cohVec α x = cohCoeff α x := rfl

lemma cohVec_mem {n : ℕ} (α : Fin n → ℂ) : cohVec α ∈ Coh n :=
  ⟨0, α, fun x => by simp [cohVec_apply]⟩

lemma Coh_unit {n : ℕ} (ψ : Ell2 (Fin n → ℕ)) (hψ : ψ ∈ Coh n) : ‖ψ‖ = 1 := by
  obtain ⟨θ, α, h⟩ := hψ
  have h2 : ‖ψ‖ ^ 2 = 1 := by
    rw [norm_sq_tsum]
    have : (fun x => ‖ψ x‖ ^ 2) = fun x => ‖cohCoeff α x‖ ^ 2 := by
      funext x; rw [h x, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [this]; exact (hasSum_cohCoeff α).tsum_eq
  nlinarith [norm_nonneg ψ]

/-! ### The lowering recursion -/

lemma cohCoeff_lower {n : ℕ} (α : Fin n → ℂ) (j : Fin n) (x : Fin n → ℕ) :
    (Real.sqrt ((x j : ℝ) + 1) : ℂ) * cohCoeff α (Function.update x j (x j + 1)) =
      α j * cohCoeff α x := by
  unfold cohCoeff
  set g : Fin n → ℕ → ℂ := fun k m =>
    (Real.exp (-‖α k‖ ^ 2 / 2) : ℂ) * α k ^ m / (Real.sqrt (m.factorial) : ℂ) with hg
  have hupd : (fun k => g k (Function.update x j (x j + 1) k)) =
      Function.update (fun k => g k (x k)) j (g j (x j + 1)) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  show (Real.sqrt ((x j : ℝ) + 1) : ℂ) * ∏ k, g k (Function.update x j (x j + 1) k) =
    α j * ∏ k, g k (x k)
  rw [hupd, Finset.prod_update_of_mem (Finset.mem_univ j),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) (fun k => g k (x k))]
  have key : (Real.sqrt ((x j : ℝ) + 1) : ℂ) * g j (x j + 1) = α j * g j (x j) := by
    simp only [hg]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    push_cast
    have h1 : (Real.sqrt ((x j : ℝ) + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : (Real.sqrt ((x j).factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)).ne'
    field_simp
    ring
  linear_combination (∏ k ∈ Finset.univ \ {j}, g k (x k)) * key

lemma cohCoeff_zero_ne {n : ℕ} (α : Fin n → ℂ) : cohCoeff α 0 ≠ 0 := by
  unfold cohCoeff
  rw [Finset.prod_ne_zero_iff]
  intro j _
  simp only [Pi.zero_apply, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    Real.sqrt_one, Complex.ofReal_one, div_one]
  exact_mod_cast (Real.exp_pos _).ne'

/-- A unit vector obeying the coherent recursion `aⱼ ψ = αⱼ ψ` is a coherent state. -/
lemma mem_Coh_of_rec {n : ℕ} (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) (α : Fin n → ℂ)
    (hrec : ∀ j x, (Real.sqrt ((x j : ℝ) + 1) : ℂ) * ψ (Function.update x j (x j + 1)) =
      α j * ψ x) : ψ ∈ Coh n := by
  set G := cohCoeff α with hG
  have key : ∀ s : ℕ, ∀ x : Fin n → ℕ, ∑ j, x j = s → ψ x * G 0 = ψ 0 * G x := by
    intro s
    induction s with
    | zero =>
      intro x hx
      have : x = 0 := by
        funext j
        have := (Finset.sum_eq_zero_iff.mp hx) j (Finset.mem_univ _)
        simpa using this
      subst this; ring
    | succ s ih =>
      intro x hx
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hx
      set x' := Function.update x j (x j - 1) with hx'def
      have hsum : ∑ k, x' k = s := by
        have e1 := Finset.sum_update_of_mem (Finset.mem_univ j) x (x j - 1)
        have e2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) x
        rw [hx'def, e1]
        omega
      have hxx : Function.update x' j (x' j + 1) = x := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hx'def]; omega
        · simp [hx'def, Function.update_of_ne hk]
      have h1 := hrec j x'
      have h2 := cohCoeff_lower α j x'
      rw [hxx] at h1 h2
      have hsq : (Real.sqrt ((x' j : ℝ) + 1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
      have hih := ih x' hsum
      apply mul_left_cancel₀ hsq
      linear_combination G 0 * h1 + α j * hih - ψ 0 * h2
  have hall : ∀ x, ψ x = (ψ 0 / G 0) * G x := by
    intro x
    have := key _ x rfl
    have hG0 := cohCoeff_zero_ne α
    rw [div_mul_eq_mul_div, eq_div_iff hG0]
    exact this
  set c := ψ 0 / G 0 with hc
  have hc1 : ‖c‖ = 1 := by
    have h2 : ‖ψ‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_sq_tsum]
      have : (fun x => ‖ψ x‖ ^ 2) = fun x => ‖c‖ ^ 2 * ‖G x‖ ^ 2 := by
        funext x; rw [hall x, norm_mul, mul_pow]
      rw [this, tsum_mul_left, (hasSum_cohCoeff α).tsum_eq, mul_one]
    rw [hψ, one_pow] at h2
    nlinarith [norm_nonneg c]
  refine ⟨Complex.arg c, α, fun x => ?_⟩
  rw [hall x]
  congr 1
  have := Complex.norm_mul_exp_arg_mul_I c
  rw [hc1, Complex.ofReal_one, one_mul] at this
  exact this.symm

/-! ### The test subspace -/

/-- The defining equations of the coherent test subspace. -/
def cohEq {n : ℕ} (f : (Fin 2 → Fin n → ℕ) → ℂ) : Prop :=
  ∀ (j : Fin n) (x : Fin 2 → Fin n → ℕ), onReg 0 (lower j) f x - onReg 1 (lower j) f x = 0

lemma onReg_lower_apply {n k : ℕ} (s : Fin k) (j : Fin n) (F : (Fin k → Fin n → ℕ) → ℂ)
    (x : Fin k → Fin n → ℕ) :
    onReg s (lower j) F x = (Real.sqrt ((x s j : ℝ) + 1) : ℂ) *
      F (Function.update x s (Function.update (x s) j (x s j + 1))) := rfl

noncomputable def cohSub (n : ℕ) : Submodule ℂ (Ell2 (Fin 2 → Fin n → ℕ)) where
  carrier := {f | cohEq (fun y => f y)}
  add_mem' := by
    intro f g hf hg j x
    have h1 := hf j x
    have h2 := hg j x
    simp only [onReg_lower_apply, lp.coeFn_add, Pi.add_apply] at h1 h2 ⊢
    linear_combination h1 + h2
  zero_mem' := by
    intro j x
    simp [onReg_lower_apply]
  smul_mem' := by
    intro c f hf j x
    have h1 := hf j x
    simp only [onReg_lower_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination c * h1

lemma cohSub_closed (n : ℕ) : IsClosed ((cohSub n : Submodule ℂ _) : Set (Ell2 (Fin 2 → Fin n → ℕ))) := by
  have hset : ((cohSub n : Submodule ℂ _) : Set (Ell2 (Fin 2 → Fin n → ℕ))) =
      ⋂ (j : Fin n), ⋂ (x : Fin 2 → Fin n → ℕ), {f : Ell2 (Fin 2 → Fin n → ℕ) |
        onReg 0 (lower j) (fun y => f y) x - onReg 1 (lower j) (fun y => f y) x = 0} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [hset]
  refine isClosed_iInter (fun j => isClosed_iInter (fun x => isClosed_eq ?_ continuous_const))
  simp only [onReg_lower_apply]
  exact (continuous_const.mul ((lp.evalCLM ℂ (fun _ => ℂ) 2 _).continuous)).sub
    (continuous_const.mul ((lp.evalCLM ℂ (fun _ => ℂ) 2 _).continuous))

lemma mem_testCoh_iff {n : ℕ} (f : Ell2 (Fin 2 → Fin n → ℕ)) :
    f ∈ testCoh n ↔ cohEq (fun y => f y) := by
  constructor
  · intro hf
    unfold testCoh at hf
    rw [Submodule.mem_closure_iff, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf
    have hle : (Submodule.span ℂ {f : Ell2 (Fin 2 → Fin n → ℕ) | ∀ (j : Fin n)
        (x : Fin 2 → Fin n → ℕ), onReg 0 (lower j) (fun y => f y) x -
          onReg 1 (lower j) (fun y => f y) x = 0} : Set _) ⊆
          ((cohSub n : Submodule ℂ _) : Set (Ell2 (Fin 2 → Fin n → ℕ))) := by
      intro g hg
      have : Submodule.span ℂ {f : Ell2 (Fin 2 → Fin n → ℕ) | ∀ (j : Fin n)
        (x : Fin 2 → Fin n → ℕ), onReg 0 (lower j) (fun y => f y) x -
          onReg 1 (lower j) (fun y => f y) x = 0} ≤ cohSub n := by
        rw [Submodule.span_le]
        intro h hh
        exact hh
      exact this hg
    have := closure_mono hle hf
    rw [(cohSub_closed n).closure_eq] at this
    exact this
  · intro hf
    unfold testCoh
    rw [Submodule.mem_closure_iff]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hf)

lemma tpow_two_apply {ι : Type*} (ψ : Ell2 ι) (x : Fin 2 → ι) :
    tpow 2 ψ x = ψ (x 0) * ψ (x 1) := by
  show ∏ j, ψ (x j) = _
  rw [Fin.prod_univ_two]

lemma cohEq_tpow_iff {n : ℕ} (ψ : Ell2 (Fin n → ℕ)) :
    cohEq (fun y => tpow 2 ψ y) ↔ ∀ (j : Fin n) (z0 z1 : Fin n → ℕ),
      (Real.sqrt ((z0 j : ℝ) + 1) : ℂ) * ψ (Function.update z0 j (z0 j + 1)) * ψ z1 =
        ψ z0 * ((Real.sqrt ((z1 j : ℝ) + 1) : ℂ) * ψ (Function.update z1 j (z1 j + 1))) := by
  constructor
  · intro h j z0 z1
    have := h j ![z0, z1]
    simp only [onReg_lower_apply, tpow_two_apply] at this
    simp at this
    linear_combination this
  · intro h j x
    simp only [onReg_lower_apply, tpow_two_apply]
    simp
    have := h j (x 0) (x 1)
    linear_combination this

lemma tpow_mem_testCoh_iff {n : ℕ} (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    tpow 2 ψ ∈ testCoh n ↔ ψ ∈ Coh n := by
  rw [mem_testCoh_iff, cohEq_tpow_iff]
  constructor
  · intro h
    obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 0 := by
      by_contra hc
      push Not at hc
      have : ψ = 0 := by ext x; simp [hc x]
      rw [this, norm_zero] at hψ
      exact zero_ne_one hψ
    set α : Fin n → ℂ := fun j =>
      (Real.sqrt ((y j : ℝ) + 1) : ℂ) * ψ (Function.update y j (y j + 1)) / ψ y with hα
    refine mem_Coh_of_rec ψ hψ α (fun j x => ?_)
    have := h j x y
    apply mul_right_cancel₀ hy
    rw [hα]
    field_simp
    linear_combination this
  · rintro ⟨θ, α, hθ⟩ j z0 z1
    have hrec : ∀ z, (Real.sqrt ((z j : ℝ) + 1) : ℂ) * ψ (Function.update z j (z j + 1)) =
        α j * ψ z := by
      intro z
      rw [hθ, hθ]
      have := cohCoeff_lower α j z
      linear_combination Complex.exp (θ * Complex.I) * this
    rw [hrec z0, hrec z1]
    ring

lemma proj_eq_self_iff {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (v : Ell2 α) :
    proj K v = v ↔ v ∈ K := by
  unfold proj
  rw [Submodule.starProjection_eq_self_iff]
  rfl

/-! ### Register permutations -/

lemma onReg_permVec {n k : ℕ} (σ : Equiv.Perm (Fin k)) (s : Fin k) (j : Fin n)
    (f : Ell2 (Fin k → Fin n → ℕ)) (x : Fin k → Fin n → ℕ) :
    onReg s (lower j) (fun y => permVec σ f y) x =
      onReg (σ s) (lower j) (fun y => f y) (fun i => x (σ.symm i)) := by
  simp only [onReg_lower_apply, permVec_apply]
  have h1 : (fun i => Function.update x s (Function.update (x s) j (x s j + 1)) (σ.symm i)) =
      Function.update (fun i => x (σ.symm i)) (σ s)
        (Function.update (x s) j (x s j + 1)) := by
    have := Function.update_comp_equiv x σ.symm s (Function.update (x s) j (x s j + 1))
    simpa [Function.comp_def] using this
  rw [h1]
  simp

lemma perm_testCoh {n : ℕ} (σ : Equiv.Perm (Fin 2)) (f : Ell2 (Fin 2 → Fin n → ℕ))
    (hf : f ∈ testCoh n) : permVec σ f ∈ testCoh n := by
  rw [mem_testCoh_iff] at hf ⊢
  intro j x
  rw [onReg_permVec, onReg_permVec]
  have hfx := hf j (fun i => x (σ.symm i))
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
  · have h1 : σ 1 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h | h
      · exact absurd (σ.injective (h.trans h0.symm)) (by decide)
      · exact h
    rw [h0, h1]; exact hfx
  · have h1 : σ 1 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h | h
      · exact h
      · exact absurd (σ.injective (h.trans h0.symm)) (by decide)
    rw [h0, h1]; linear_combination -hfx

/-! ### Spectral gap from the spectrum of `Ξ` -/

lemma gap_of_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (h : ∀ z ∈ spectrum ℂ T, z = 1 ∨ (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2)) :
    HasGapAtLeast T (1 / 2) := by
  intro z hz
  have hone : (1 : E →L[ℂ] E) = algebraMap ℂ (E →L[ℂ] E) 1 := (map_one _).symm
  rw [hone, ← spectrum.singleton_sub_eq] at hz
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  rw [Set.mem_singleton_iff] at ha
  subst ha
  rcases h b hb with hb1 | ⟨him, hre0, hre1⟩
  · left; rw [hb1]; ring
  · right
    simp only [Complex.sub_re, Complex.one_re]
    linarith

end W31C

/-- **Theorem 8.1.** Tolerant tester for coherent states (two copies per round). -/
theorem solution :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → (2 * Real.sqrt 2) * ε₁ < ε₂ →
      0 < δ → δ < 1 / 2 →
      ∃ T : BlockTester (Fin n → ℕ) 2, IsTester (Coh n) T ε₁ ε₂ δ ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - (2 * Real.sqrt 2) * ε₁) ^ 2) := by
  obtain ⟨A₀, hA₀, h36⟩ := theorem_3_6
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (A₀ / (1 / 4) + 1 / Real.log 2), by positivity, ?_⟩
  intro n δ ε₁ ε₂ h0 h12 h21 hβ hδ hδ'
  have hne : (Coh n).Nonempty := ⟨_, W31C.cohVec_mem 0⟩
  have hunit : ∀ φ ∈ Coh n, ‖φ‖ = 1 := fun φ hφ => W31C.Coh_unit φ hφ
  -- the sandwich bound of Theorem 3.5 with `k = 2`, `m = 3`, `Δ = 1/2` (Lemma 8.3)
  have hbounds : ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
      (1 / 4 : ℝ) * distTo ψ (Coh n) ^ 2 ≤
          1 - (inner ℂ (tpow 2 ψ) (proj (testCoh n) (tpow 2 ψ))).re ∧
        1 - (inner ℂ (tpow 2 ψ) (proj (testCoh n) (tpow 2 ψ))).re ≤
          2 * distTo ψ (Coh n) ^ 2 := by
    intro ψ hψ
    have h35 := theorem_3_5 (Coh n) 2 3 (testCoh n) (1 / 2) hne hunit (by norm_num) (by norm_num)
      (fun σ f hf => W31C.perm_testCoh σ f hf)
      (fun φ hφ => by rw [W31C.proj_eq_self_iff]; exact W31C.tpow_mem_testCoh_iff φ hφ)
      (by norm_num) (by norm_num) (W31C.gap_of_spec _ (lemma_8_3 n).2) ψ hψ
    have hα : min (1 / 2 : ℝ) ((((3 : ℕ) : ℝ) * ((3 : ℕ) - 1) * (1 / 2) - ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1)) /
        ((((3 : ℕ) : ℝ) - (2 : ℕ)) * ((3 : ℕ) + (2 : ℕ) - 1))) = 1 / 4 := by norm_num
    rw [hα] at h35
    exact h35
  have hE₀ : (proj (testCoh n)).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    unfold proj
    rw [← Submodule.starProjection_bot (𝕜 := ℂ)]
    exact Submodule.starProjection_le_starProjection_iff.mpr bot_le
  have hE₁ : (1 - proj (testCoh n)).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive, sub_nonneg]
    unfold proj
    rw [← Submodule.starProjection_top' (𝕜 := ℂ)]
    exact Submodule.starProjection_le_starProjection_iff.mpr le_top
  have hsq : Real.sqrt (2 / (1 / 4)) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) / (1 / 4) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  set β := 2 * Real.sqrt 2 with hβdef
  have hβ0 : 0 ≤ β := by positivity
  set x := ε₂ - β * ε₁ with hxdef
  have hx0 : 0 < x := by rw [hxdef]; linarith
  have hx1 : x ≤ 1 := by
    have : 0 ≤ β * ε₁ := mul_nonneg hβ0 h0
    rw [hxdef]; linarith
  set L := Real.log (1 / δ) with hLdef
  have hL2 : Real.log 2 ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL2
  set t : ℕ := ⌈A₀ * L / ((1 / 4) * x ^ 2)⌉₊ with htdef
  have htest := h36 (Coh n) (proj (testCoh n)) hE₀ hE₁ 2 (1 / 4) hne hunit
    (by norm_num) (by norm_num) (by norm_num) hbounds δ ε₁ ε₂ hδ hδ' h0 h12 h21.le
    (by rw [hsq]; exact hβ) t (by rw [hsq]; exact Nat.le_ceil _)
  refine ⟨algorithm1 (proj (testCoh n)) hE₀ hE₁ t ε₁ ε₂ 2 (1 / 4), htest, ?_⟩
  show ((2 * t : ℕ) : ℝ) ≤ _
  have hx2 : 0 < x ^ 2 := by positivity
  have hx21 : x ^ 2 ≤ 1 := by nlinarith
  have harg : 0 ≤ A₀ * L / ((1 / 4) * x ^ 2) := by positivity
  have ht : (t : ℝ) ≤ A₀ * L / ((1 / 4) * x ^ 2) + 1 := (Nat.ceil_lt_add_one harg).le
  have h1 : A₀ * L / ((1 / 4) * x ^ 2) = (A₀ / (1 / 4)) * (L / x ^ 2) := by
    field_simp
  have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * (L / x ^ 2) := by
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity), one_mul]
    calc Real.log 2 * x ^ 2 ≤ Real.log 2 * 1 := by gcongr
      _ ≤ L := by linarith
  push_cast
  rw [h1] at ht
  nlinarith
