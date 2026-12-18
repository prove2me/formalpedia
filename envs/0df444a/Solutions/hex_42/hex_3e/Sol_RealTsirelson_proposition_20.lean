-- Prove2me | solution 1 for RealTsirelson.proposition_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:32.250094+00:00
-- url     : https://prove2.me/submissions/e78fb3ba-1b20-4414-b0b9-4aeb82f18d9d

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_b3.hex_6e.Def_RealQT_AdaptiveProtocol
import Definitions.hex_ab.hex_12.Def_RealTsirelson_FinProtocol

open scoped Kronecker Matrix ComplexOrder

open RealTsirelson
private lemma rt8_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rt8_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rt8_apply, RealQT.I2, RealQT.J2]

private lemma rt8_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rt8_apply, RealQT.I2, RealQT.J2]

private lemma rt8_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rt8_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rt8_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rt8_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rt8_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt8_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt8_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt8_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rt8_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rt8_apply, rt8_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rt8_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rt8_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rt8_10] using this

private lemma rt8_J {ι : Type*} [DecidableEq ι] :
    RealQT.J2 ⊗ₖ (1 : Matrix ι ι ℝ) = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt8_apply]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

/-- The phase vector `u = (1, i)`. -/
private def rt8u (s : Fin 2) : ℂ := if s = 0 then 1 else Complex.I

/-- `V : ℂ² ⊗ ℂ^d → ℂ^d`, `V(e_s ⊗ e_a) = u_s e_a`. -/
private def rt8V (ι : Type*) [DecidableEq ι] : Matrix ι (Fin 2 × ι) ℂ :=
  fun a p => if p.2 = a then rt8u p.1 else 0

private lemma rt8_V_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ)
    (a : ι) (p : Fin 2 × ι) : (rt8V ι * M) a p = ∑ s : Fin 2, rt8u s * M (s, a) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [rt8V]
  · intro b _ hb; simp [rt8V, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `Γ(A) = Re(V† A V)`. -/
private lemma rt8_stdMap_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    RealQT.stdMap A = ((rt8V ι)ᴴ * A * rt8V ι).map Complex.re := by
  ext ⟨s, a⟩ ⟨t, b⟩
  rw [rt8_apply, Matrix.map_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · fin_cases s <;> fin_cases t <;>
        simp [rt8V, rt8u, Matrix.conjTranspose_apply, RealQT.I2, RealQT.J2]
    · intro c _ hc
      simp [rt8V, Matrix.conjTranspose_apply, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro c _ hc
    simp [rt8V, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- The real part of a complex positive semidefinite matrix is positive semidefinite. -/
private lemma rt8_re_posSemidef {n : Type*} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    (M.map Complex.re).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    have := congrFun (congrFun hM.1 i) j
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]
    simp
  · intro x
    have h := hM.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hre : (star (fun i => (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i => (x i : ℂ))).re =
        star x ⬝ᵥ (M.map Complex.re *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, star_trivial,
        Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [← hre]
    exact (Complex.nonneg_iff.mp h).1

private lemma rt8_stdMap_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.PosSemidef) : (RealQT.stdMap A).PosSemidef := by
  rw [rt8_stdMap_eq]
  exact rt8_re_posSemidef _ (hA.conjTranspose_mul_mul_same _)

/-- `V Γ(A) V† = 2A`. -/
private lemma rt8_key {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    rt8V ι * (RealQT.stdMap A).map (fun x => (x : ℂ)) * (rt8V ι)ᴴ = (2 : ℂ) • A := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [rt8_V_mul, Matrix.map_apply, rt8_apply]
  rw [Fin.sum_univ_two, Finset.sum_eq_single b, Finset.sum_eq_single b]
  · simp [rt8V, rt8u, Matrix.conjTranspose_apply, RealQT.I2, RealQT.J2, Fin.sum_univ_two]
    apply Complex.ext <;> simp <;> ring
  · intro c _ hc; simp [rt8V, Matrix.conjTranspose_apply, hc]
  · intro h; exact absurd (Finset.mem_univ b) h
  · intro c _ hc; simp [rt8V, Matrix.conjTranspose_apply, hc]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma rt8_trace_re {n : Type*} [Fintype n] (Xc : Matrix n n ℂ) (M : Matrix n n ℝ) :
    ((Xc.map Complex.re) * M).trace = (Xc * M.map (fun x => (x : ℂ))).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]


set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

/-! ### Phases -/

private lemma p20u_norm (s : Fin 2) : star (rt8u s) * rt8u s = 1 := by
  fin_cases s <;> simp [rt8u]

private lemma p20u_sum_sq : ∑ s : Fin 2, rt8u s * rt8u s = 0 := by
  simp [rt8u, Fin.sum_univ_two]

/-- Phase of a configuration `s : F → Fin 2`. -/
private def p20ph {F : Type} [Fintype F] (s : F → Fin 2) : ℂ := ∏ i, rt8u (s i)

private lemma p20ph_norm {F : Type} [Fintype F] (s : F → Fin 2) :
    star (p20ph s) * p20ph s = 1 := by
  unfold p20ph
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => p20u_norm _)

private lemma p20_sum_prod {F : Type} [Fintype F] [DecidableEq F] {X : F → Type}
    [∀ i, Fintype (X i)] (f : ∀ i, X i → ℂ) :
    ∑ x : (∀ i, X i), ∏ i, f i (x i) = ∏ i, ∑ y, f i y := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ### The matrix `W = ⊗ᵢ V` -/

/-- `W(a, x) = ∏ᵢ V(aᵢ, xᵢ)`. -/
private def p20W {F : Type} [Fintype F] (κ : F → Type) [∀ i, DecidableEq (κ i)] :
    Matrix (∀ i, κ i) (∀ i, Fin 2 × κ i) ℂ :=
  fun a x => ∏ i, rt8V (κ i) (a i) (x i)

private lemma p20W_apply {F : Type} [Fintype F] (κ : F → Type) [∀ i, DecidableEq (κ i)]
    (a : ∀ i, κ i) (x : ∀ i, Fin 2 × κ i) :
    p20W κ a x = if (fun i => (x i).2) = a then p20ph (fun i => (x i).1) else 0 := by
  unfold p20W p20ph rt8V
  split_ifs with h
  · subst h
    simp
  · have : ∃ i, (x i).2 ≠ a i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma p20W_mul_conjT {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    p20W κ * (p20W κ)ᴴ = ((2 : ℂ) ^ Fintype.card F) • (1 : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, p20W, star_prod, ← Finset.prod_mul_distrib]
  have key : (∑ j : (∀ i, Fin 2 × κ i), ∏ x, rt8V (κ x) (a x) (j x) * star (rt8V (κ x) (b x) (j x)))
      = ∏ x, ∑ y : Fin 2 × κ x, rt8V (κ x) (a x) y * star (rt8V (κ x) (b x) y) :=
    p20_sum_prod (fun x y => rt8V (κ x) (a x) y * star (rt8V (κ x) (b x) y))
  rw [key]
  have hsite : ∀ i, ∑ y : Fin 2 × κ i, rt8V (κ i) (a i) y * star (rt8V (κ i) (b i) y) =
      if a i = b i then 2 else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    simp only [rt8V]
    split_ifs with hab
    · rw [← hab]
      have h1 : ∀ s : Fin 2, ∑ c : κ i, (if c = a i then rt8u s else 0) *
          star (if c = a i then rt8u s else 0) = rt8u s * star (rt8u s) := by
        intro s
        rw [Finset.sum_eq_single (a i)]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h1]
      simp [rt8u, Fin.sum_univ_two]
      norm_num
    · apply Finset.sum_eq_zero
      intro s _
      apply Finset.sum_eq_zero
      intro c _
      by_cases h1 : c = a i
      · have h2 : c ≠ b i := fun h => hab (h1 ▸ h)
        simp [h2]
      · simp [h1]
  simp only [hsite, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hab
  · subst hab
    simp [Finset.prod_const, Finset.card_univ]
  · have : ∃ i, a i ≠ b i := by
      by_contra hc
      push Not at hc
      exact hab (funext hc)
    obtain ⟨i, hi⟩ := this
    rw [mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma p20W_mul_T {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    p20W κ * (p20W κ)ᵀ = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, p20W, ← Finset.prod_mul_distrib]
  have key : (∑ j : (∀ i, Fin 2 × κ i), ∏ x, rt8V (κ x) (a x) (j x) * rt8V (κ x) (b x) (j x))
      = ∏ x, ∑ y : Fin 2 × κ x, rt8V (κ x) (a x) y * rt8V (κ x) (b x) y :=
    p20_sum_prod (fun x y => rt8V (κ x) (a x) y * rt8V (κ x) (b x) y)
  rw [key]
  obtain ⟨i0⟩ := ‹Nonempty F›
  apply Finset.prod_eq_zero (Finset.mem_univ i0)
  rw [Fintype.sum_prod_type]
  simp only [rt8V]
  by_cases hab : a i0 = b i0
  · rw [← hab]
    have h1 : ∀ s : Fin 2, ∑ c : κ i0, (if c = a i0 then rt8u s else 0) *
        (if c = a i0 then rt8u s else 0) = rt8u s * rt8u s := by
      intro s
      rw [Finset.sum_eq_single (a i0)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h1]
    simp [rt8u, Fin.sum_univ_two]
  · apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro c _
    by_cases h1 : c = a i0
    · have h2 : c ≠ b i0 := fun h => hab (h1 ▸ h)
      simp [h2]
    · simp [h1]

/-- Single-site intertwining `V Γ(M) = M V`. -/
private lemma p20_site {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (a : ι)
    (y : Fin 2 × ι) :
    ∑ z : Fin 2 × ι, rt8V ι a z * (RealQT.stdMap M z y : ℂ) = M a y.2 * rt8u y.1 := by
  rw [Fintype.sum_prod_type]
  simp only [rt8V]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨t, b⟩ := y
  simp only [rt8_apply, Fin.sum_univ_two]
  rcases (show t = 0 ∨ t = 1 by fin_cases t <;> simp) with rfl | rfl <;>
    simp [rt8u, RealQT.I2, RealQT.J2, Matrix.one_apply] <;> apply Complex.ext <;> simp <;> ring

private lemma p20W_stdMap {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    p20W κ * (kronPi (fun i => RealQT.stdMap (M i))).map (fun r : ℝ => (r : ℂ)) =
      kronPi M * p20W κ := by
  ext a y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply, kronPi, Matrix.of_apply, p20W, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  have k1 : (∑ j : (∀ i, Fin 2 × κ i), ∏ x, rt8V (κ x) (a x) (j x) *
      ((RealQT.stdMap (M x) (j x) (y x) : ℝ) : ℂ)) =
      ∏ x, ∑ z : Fin 2 × κ x, rt8V (κ x) (a x) z * ((RealQT.stdMap (M x) z (y x) : ℝ) : ℂ) :=
    p20_sum_prod (fun x z => rt8V (κ x) (a x) z * ((RealQT.stdMap (M x) z (y x) : ℝ) : ℂ))
  have k2 : (∑ j : (∀ i, κ i), ∏ x, M x (a x) (j x) * rt8V (κ x) (j x) (y x)) =
      ∏ x, ∑ c : κ x, M x (a x) c * rt8V (κ x) c (y x) :=
    p20_sum_prod (fun x c => M x (a x) c * rt8V (κ x) c (y x))
  rw [k1, k2]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [p20_site]
  simp only [rt8V]
  rw [Finset.sum_eq_single (y i).2]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The state map -/

/-- `Φ₀(ρ) = 2⁻ⁿ Re(W† ρ W)`, written without instances. -/
private noncomputable def p20Φ0 (n : ℕ) (κ : Fin n → Type) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  fun x y => ((2 : ℝ) ^ n)⁻¹ * (star (p20ph (fun i => (x i).1)) * p20ph (fun i => (y i).1) *
    ρ (fun i => (x i).2) (fun i => (y i).2)).re

private lemma p20WρW {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (x y : ∀ i, Fin 2 × κ i) :
    ((p20W κ)ᴴ * ρ * p20W κ) x y = star (p20ph (fun i => (x i).1)) * p20ph (fun i => (y i).1) *
      ρ (fun i => (x i).2) (fun i => (y i).2) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, p20W_apply]
  rw [Finset.sum_eq_single (fun i => (y i).2)]
  · rw [if_pos rfl, Finset.sum_mul, Finset.sum_eq_single (fun i => (x i).2)]
    · rw [if_pos rfl]; ring
    · intro c _ hc; rw [if_neg (Ne.symm hc)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; rw [if_neg (Ne.symm hc)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma p20Φ0_eq (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    p20Φ0 n κ ρ = ((2 : ℝ) ^ n)⁻¹ • ((p20W κ)ᴴ * ρ * p20W κ).map Complex.re := by
  ext x y
  simp only [p20Φ0, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, p20WρW]

/-! ### Helper identities for the realified on-site actions -/

private lemma p20_stdMap_sum {ι α : Type} [Fintype α] (E : α → Matrix ι ι ℂ) :
    RealQT.stdMap (∑ a, E a) = ∑ a, RealQT.stdMap (E a) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty =>
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [rt8_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rt8_add, ih]

private lemma p20_kron_transpose {F : Type} [Fintype F] {κ : F → Type}
    (M : ∀ i, Matrix (κ i) (κ i) ℝ) : (kronPi M)ᵀ = kronPi (fun i => (M i)ᵀ) := by
  ext x y; simp [kronPi]

private lemma p20_kron_conjT {F : Type} [Fintype F] {κ : F → Type}
    (M : ∀ i, Matrix (κ i) (κ i) ℂ) : (kronPi M)ᴴ = kronPi (fun i => (M i)ᴴ) := by
  ext x y; simp [kronPi, Matrix.conjTranspose_apply, star_prod]

private lemma p20_map_ofReal_conjT {m : Type} (P : Matrix m m ℝ) :
    (P.map (fun r : ℝ => (r : ℂ)))ᴴ = Pᵀ.map (fun r : ℝ => (r : ℂ)) := by
  ext x y; simp [Matrix.conjTranspose_apply]

/-- `Γ(M) W† = W† M` on the realified on-site action. -/
private lemma p20_GWct {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    (kronPi (fun i => RealQT.stdMap (M i))).map (fun r : ℝ => (r : ℂ)) * (p20W κ)ᴴ =
      (p20W κ)ᴴ * kronPi M := by
  have h := p20W_stdMap κ (fun i => (M i)ᴴ)
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, p20_map_ofReal_conjT,
    p20_kron_transpose, p20_kron_conjT] at h2
  simp only [Matrix.conjTranspose_conjTranspose] at h2
  have e : (fun i => (RealQT.stdMap (M i)ᴴ)ᵀ) = fun i => RealQT.stdMap (M i) := by
    funext i
    rw [← rt8_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [e] at h2
  exact h2

private lemma p20_re_sandwich {m : Type} [Fintype m] (P Q : Matrix m m ℝ) (X : Matrix m m ℂ) :
    P * X.map Complex.re * Q =
      (P.map (fun r : ℝ => (r : ℂ)) * X * Q.map (fun r : ℝ => (r : ℂ))).map Complex.re := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.map_apply, Complex.re_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun w _ => ?_))
  simp [Complex.mul_re]

private lemma p20_trace_re_left {m : Type} [Fintype m] (P : Matrix m m ℝ) (X : Matrix m m ℂ) :
    (P * X.map Complex.re).trace = (P.map (fun r : ℝ => (r : ℂ)) * X).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma p20_trace_WρW {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (K ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    ((p20W κ)ᴴ * K * ρ * p20W κ).trace = (2 : ℂ) ^ Fintype.card F * (K * ρ).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p20W_mul_conjT]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-! ### The conjuncts for states and effects -/

private lemma p20_density (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρ : RealQT.IsDensity ρ) :
    RealQT.IsDensity (p20Φ0 n κ ρ) := by
  rw [p20Φ0_eq]
  refine ⟨(rt8_re_posSemidef _ (hρ.1.conjTranspose_mul_mul_same _)).smul (by positivity), ?_⟩
  rw [Matrix.trace_smul, smul_eq_mul]
  have h1 : (((p20W κ)ᴴ * ρ * p20W κ).map Complex.re).trace =
      (((p20W κ)ᴴ * ρ * p20W κ)).trace.re := by
    simp [Matrix.trace, Complex.re_sum]
  have h2 := p20_trace_WρW κ 1 ρ
  rw [Matrix.mul_one, Matrix.one_mul, hρ.2, mul_one, Fintype.card_fin] at h2
  rw [h1, h2]
  have : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
    rw [show (2 : ℂ) ^ n = ((2 : ℝ) ^ n : ℝ) by push_cast; ring, Complex.ofReal_re]
  rw [this]
  field_simp

private lemma p20_povm (κ : Type) [Fintype κ] [DecidableEq κ] (α : Type) [Fintype α]
    (E : α → Matrix κ κ ℂ) (hE : RealQT.IsPOVM E) :
    RealQT.IsPOVM (fun a => RealQT.stdMap (E a)) := by
  refine ⟨fun a => rt8_stdMap_posSemidef _ (hE.1 a), ?_⟩
  rw [← p20_stdMap_sum, hE.2, rt8_one]

private lemma p20_state_cov (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (U : ∀ i, Matrix (κ i) (κ i) ℂ)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hinv : kronPi U * ρ * star (kronPi U) = ρ) :
    kronPi (fun i => RealQT.stdMap (U i)) * p20Φ0 n κ ρ *
      (kronPi (fun i => RealQT.stdMap (U i)))ᵀ = p20Φ0 n κ ρ := by
  rw [p20Φ0_eq, Matrix.mul_smul, Matrix.smul_mul, p20_re_sandwich]
  congr 2
  have hGW := p20_GWct κ U
  have hWG : p20W κ * ((kronPi (fun i => RealQT.stdMap (U i)))ᵀ).map (fun r : ℝ => (r : ℂ)) =
      (kronPi U)ᴴ * p20W κ := by
    have h := congrArg Matrix.conjTranspose hGW
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      p20_map_ofReal_conjT] at h
  calc (kronPi fun i => RealQT.stdMap (U i)).map (fun r : ℝ => (r : ℂ)) *
        ((p20W κ)ᴴ * ρ * p20W κ) *
        ((kronPi fun i => RealQT.stdMap (U i))ᵀ).map (fun r : ℝ => (r : ℂ))
      = ((kronPi fun i => RealQT.stdMap (U i)).map (fun r : ℝ => (r : ℂ)) * (p20W κ)ᴴ) * ρ *
        (p20W κ * ((kronPi fun i => RealQT.stdMap (U i))ᵀ).map (fun r : ℝ => (r : ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (p20W κ)ᴴ * (kronPi U * ρ * star (kronPi U)) * p20W κ := by
        rw [hGW, hWG, Matrix.star_eq_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = (p20W κ)ᴴ * ρ * p20W κ := by rw [hinv]

private lemma p20_effect_cov (κ : Type) [Fintype κ] [DecidableEq κ] (U E : Matrix κ κ ℂ)
    (hinv : U * E * star U = E) :
    RealQT.stdMap U * RealQT.stdMap E * (RealQT.stdMap U)ᵀ = RealQT.stdMap E := by
  rw [← rt8_conjTranspose, ← rt8_mul, ← rt8_mul, ← Matrix.star_eq_conjTranspose, hinv]

private lemma p20_stat (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (E : ∀ i, Matrix (κ i) (κ i) ℂ) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    (kronPi (fun i => RealQT.stdMap (E i)) * p20Φ0 n κ ρ).trace = (kronPi E * ρ).trace.re := by
  rw [p20Φ0_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, p20_trace_re_left]
  have e : (kronPi fun i => RealQT.stdMap (E i)).map (fun r : ℝ => (r : ℂ)) *
      ((p20W κ)ᴴ * ρ * p20W κ) = (p20W κ)ᴴ * kronPi E * ρ * p20W κ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, p20_GWct]
  rw [e, p20_trace_WρW, Fintype.card_fin]
  have : ((2 : ℂ) ^ n * (kronPi E * ρ).trace).re = (2 : ℝ) ^ n * (kronPi E * ρ).trace.re := by
    rw [show (2 : ℂ) ^ n = ((2 : ℝ) ^ n : ℝ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [this]
  field_simp

/-! ### The block-channel map -/

/-- `Q = 2^{1-|F|} Re(W† W)`. -/
private noncomputable def p20Q {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  (2 * ((2 : ℝ) ^ Fintype.card F)⁻¹) • ((p20W κ)ᴴ * p20W κ).map Complex.re

/-- The real block channel on a nonempty block. -/
private noncomputable def p20Sne {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (Y : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℝ :=
  (2 * ((4 : ℝ) ^ Fintype.card F)⁻¹) •
      ((p20W κout)ᴴ * E (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ) *
        p20W κout).map Complex.re +
    ((Y.trace - (p20Q κin * Y).trace) / (Fintype.card (∀ i, Fin 2 × κout i) : ℝ)) • 1

/-- The real block channel on an empty block (the identity of the one-dimensional space). -/
private def p20Se {F : Type} (hF : IsEmpty F) (κin κout : F → Type)
    (Y : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℝ :=
  fun _ _ => Y (fun i => (hF.false i).elim) (fun i => (hF.false i).elim)

open Classical in
/-- The real block channel. -/
private noncomputable def p20S {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ) :
    Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ →
      Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℝ :=
  if hF : IsEmpty F then p20Se hF κin κout else p20Sne κin κout E

private lemma p20S_ne {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (h : ¬ IsEmpty F) : p20S κin κout E = p20Sne κin κout E := by
  unfold p20S
  rw [dif_neg h]

private lemma p20S_e {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (h : IsEmpty F) : p20S κin κout E = p20Se h κin κout := by
  unfold p20S
  rw [dif_pos h]

private lemma p20_map_re_ofReal {m : Type} (Z : Matrix m m ℂ) :
    (Z.map Complex.re).map (fun r : ℝ => (r : ℂ)) = (1 / 2 : ℂ) • (Z + Z.map (starRingEnd ℂ)) := by
  ext x y
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [Complex.re_eq_add_conj]
  ring

private lemma p20_map_im_ofReal {m : Type} (Z : Matrix m m ℂ) :
    (Z.map Complex.im).map (fun r : ℝ => (r : ℂ)) =
      (1 / (2 * Complex.I)) • (Z - Z.map (starRingEnd ℂ)) := by
  ext x y
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [Complex.im_eq_sub_conj]
  ring

private lemma p20_conj_mul {m n p : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext x y
  simp [Matrix.mul_apply, map_sum]

private lemma p20_conj_conjT {m n : Type} (A : Matrix m n ℂ) :
    (Aᴴ).map (starRingEnd ℂ) = Aᵀ := by
  ext x y; simp [Matrix.conjTranspose_apply]

/-- `W C̄ W† = 0` for `C = W† X W` (nonempty block). -/
private lemma p20_WCbarW {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (X : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    p20W κ * ((p20W κ)ᴴ * X * p20W κ).map (starRingEnd ℂ) * (p20W κ)ᴴ = 0 := by
  rw [p20_conj_mul, p20_conj_mul, p20_conj_conjT]
  have h := p20W_mul_T κ
  calc p20W κ * ((p20W κ)ᵀ * X.map (starRingEnd ℂ) * (p20W κ).map (starRingEnd ℂ)) * (p20W κ)ᴴ
      = (p20W κ * (p20W κ)ᵀ) * X.map (starRingEnd ℂ) * (p20W κ).map (starRingEnd ℂ) *
          (p20W κ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h]; simp

private lemma p20_WCW {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (X : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    p20W κ * ((p20W κ)ᴴ * X * p20W κ) * (p20W κ)ᴴ = ((4 : ℂ) ^ Fintype.card F) • X := by
  have h := p20W_mul_conjT κ
  calc p20W κ * ((p20W κ)ᴴ * X * p20W κ) * (p20W κ)ᴴ
      = (p20W κ * (p20W κ)ᴴ) * X * (p20W κ * (p20W κ)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = ((4 : ℂ) ^ Fintype.card F) • X := by
      rw [h]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      congr 1
      rw [← mul_pow]; norm_num

/-- Complexified trace term vanishes on `W† X W`. -/
private lemma p20_trQ {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (X : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    ((p20Q κ).map (fun r : ℝ => (r : ℂ)) * ((p20W κ)ᴴ * X * p20W κ)).trace =
      ((p20W κ)ᴴ * X * p20W κ).trace := by
  have hQ : (p20Q κ).map (fun r : ℝ => (r : ℂ)) =
      (((2 : ℂ) ^ Fintype.card F)⁻¹) • ((p20W κ)ᴴ * p20W κ + (p20W κ)ᵀ * (p20W κ).map (starRingEnd ℂ)) := by
    unfold p20Q
    have hsm : ∀ (c : ℝ) (M : Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ),
        (c • M).map (fun r : ℝ => (r : ℂ)) = (c : ℂ) • M.map (fun r : ℝ => (r : ℂ)) := by
      intro c M; ext x y; simp
    rw [hsm, p20_map_re_ofReal, p20_conj_mul, p20_conj_conjT, smul_smul]
    congr 1
    push_cast
    field_simp
  rw [hQ, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add]
  have h1 : ((p20W κ)ᴴ * p20W κ * ((p20W κ)ᴴ * X * p20W κ)).trace =
      ((4 : ℂ) ^ Fintype.card F) * X.trace := by
    rw [Matrix.trace_mul_comm]
    have : (p20W κ)ᴴ * X * p20W κ * ((p20W κ)ᴴ * p20W κ) =
        (p20W κ)ᴴ * (X * (p20W κ * (p20W κ)ᴴ)) * p20W κ := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, p20W_mul_conjT]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_pow]; norm_num
  have h2 : ((p20W κ)ᵀ * (p20W κ).map (starRingEnd ℂ) * ((p20W κ)ᴴ * X * p20W κ)).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    have : (p20W κ)ᴴ * X * p20W κ * ((p20W κ)ᵀ * (p20W κ).map (starRingEnd ℂ)) =
        (p20W κ)ᴴ * X * (p20W κ * (p20W κ)ᵀ) * (p20W κ).map (starRingEnd ℂ) := by
      simp only [Matrix.mul_assoc]
    rw [this, p20W_mul_T]; simp
  have h3 : ((p20W κ)ᴴ * X * p20W κ).trace = (2 : ℂ) ^ Fintype.card F * X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, p20W_mul_conjT]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h1, h2, h3, smul_eq_mul, add_zero]
  have h2ne : (2 : ℂ) ^ Fintype.card F ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [show (4 : ℂ) ^ Fintype.card F = (2 : ℂ) ^ Fintype.card F * (2 : ℂ) ^ Fintype.card F by
    rw [← mul_pow]; norm_num]
  field_simp

/-- The block identity: the complexification of `S` sends `W† X W` to `W† E(X) W`. -/
private lemma p20S_block {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (hadd : ∀ X Y, E (X + Y) = E X + E Y) (hsmul : ∀ (c : ℂ) X, E (c • X) = c • E X)
    (X : Matrix (∀ i, κin i) (∀ i, κin i) ℂ) :
    (p20S κin κout E (((p20W κin)ᴴ * X * p20W κin).map Complex.re)).map (fun r : ℝ => (r : ℂ)) +
      Complex.I • (p20S κin κout E (((p20W κin)ᴴ * X * p20W κin).map Complex.im)).map
        (fun r : ℝ => (r : ℂ)) = (p20W κout)ᴴ * E X * p20W κout := by
  have hne : ¬ IsEmpty F := not_isEmpty_of_nonempty F
  set C := (p20W κin)ᴴ * X * p20W κin with hC
  have hE0 : E 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    calc E 0 = E 0 + E 0 - E 0 := by abel
      _ = E 0 - E 0 := by rw [← h]
      _ = 0 := sub_self _
  -- inputs to `E`
  have hin_re : p20W κin * (C.map Complex.re).map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ =
      ((4 : ℂ) ^ Fintype.card F / 2) • X := by
    rw [p20_map_re_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      hC, p20_WCW, p20_WCbarW, add_zero, smul_smul]
    congr 1; ring
  have hin_im : p20W κin * (C.map Complex.im).map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ =
      ((4 : ℂ) ^ Fintype.card F / (2 * Complex.I)) • X := by
    rw [p20_map_im_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hC, p20_WCW, p20_WCbarW, sub_zero, smul_smul]
    congr 1; ring
  -- traces
  have htr : ∀ (f : ℂ → ℝ), (∀ z w : ℂ, f (z + w) = f z + f w) → (∀ (r : ℝ) (z : ℂ), f (r * z) = r * f z) →
      True := fun _ _ _ => trivial
  have htrre : (C.map Complex.re).trace - (p20Q κin * C.map Complex.re).trace = 0 := by
    have e1 : (C.map Complex.re).trace = (C.trace).re := by simp [Matrix.trace, Complex.re_sum]
    have e2 : (p20Q κin * C.map Complex.re).trace =
        ((p20Q κin).map (fun r : ℝ => (r : ℂ)) * C).trace.re := p20_trace_re_left _ _
    rw [e1, e2, hC, p20_trQ, sub_self]
  have htrim : (C.map Complex.im).trace - (p20Q κin * C.map Complex.im).trace = 0 := by
    have e1 : (C.map Complex.im).trace = (C.trace).im := by simp [Matrix.trace, Complex.im_sum]
    have e2 : (p20Q κin * C.map Complex.im).trace =
        ((p20Q κin).map (fun r : ℝ => (r : ℂ)) * C).trace.im := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Complex.im_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [e1, e2, hC, p20_trQ, sub_self]
  rw [p20S_ne κin κout E hne]
  unfold p20Sne
  rw [hin_re, hin_im, hsmul, hsmul, htrre, htrim]
  simp only [zero_div, zero_smul, add_zero]
  set Z := (p20W κout)ᴴ * E X * p20W κout with hZ
  have hZ1 : (p20W κout)ᴴ * (((4 : ℂ) ^ Fintype.card F / 2) • E X) * p20W κout =
      ((4 : ℂ) ^ Fintype.card F / 2) • Z := by
    rw [hZ, Matrix.mul_smul, Matrix.smul_mul]
  have hZ2 : (p20W κout)ᴴ * (((4 : ℂ) ^ Fintype.card F / (2 * Complex.I)) • E X) * p20W κout =
      ((4 : ℂ) ^ Fintype.card F / (2 * Complex.I)) • Z := by
    rw [hZ, Matrix.mul_smul, Matrix.smul_mul]
  rw [hZ1, hZ2]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have h4 : (4 : ℂ) ^ Fintype.card F = (((4 : ℝ) ^ Fintype.card F : ℝ) : ℂ) := by push_cast; ring
  rw [h4]
  set q : ℝ := (4 : ℝ) ^ Fintype.card F with hq
  have hqpos : 0 < q := by positivity
  apply Complex.ext
  · simp [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    field_simp
  · simp [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    field_simp

/-! ### Blocks -/

/-- Splitting a configuration into its blocks. -/
private def p20blk {n p : ℕ} (b : Fin n → Fin p) (X : Fin n → Type) :
    (∀ i, X i) ≃ (∀ β, ∀ i : {i // b i = β}, X i.1) where
  toFun x β i := x i.1
  invFun z i := z (b i) ⟨i, rfl⟩
  left_inv x := rfl
  right_inv z := by
    funext β ⟨i, hi⟩
    subst hi
    rfl

private lemma p20_sum_blocks {n p : ℕ} (b : Fin n → Fin p) {X : Fin n → Type}
    [∀ i, Fintype (X i)] (g : ∀ β, (∀ i : {i // b i = β}, X i.1) → ℂ) :
    ∑ x : (∀ i, X i), ∏ β, g β (fun i => x i.1) = ∏ β, ∑ u, g β u := by
  rw [← p20_sum_prod]
  exact Equiv.sum_comp (p20blk b X) (fun z => ∏ β, g β (z β))

private lemma p20ph_blocks {n p : ℕ} (b : Fin n → Fin p) (s : Fin n → Fin 2) :
    p20ph s = ∏ β, p20ph (fun i : {i // b i = β} => s i.1) := by
  unfold p20ph
  exact (Fintype.prod_fiberwise b (fun i => rt8u (s i))).symm

private lemma p20_ind_blocks {n p : ℕ} (b : Fin n → Fin p) {X : Fin n → Type}
    [∀ i, DecidableEq (X i)] (x a : ∀ i, X i) :
    (if x = a then (1 : ℂ) else 0) =
      ∏ β, (if (fun i : {i // b i = β} => x i.1) = (fun i : {i // b i = β} => a i.1)
        then (1 : ℂ) else 0) := by
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h β; rw [h]
  · intro h
    funext i
    exact congrFun (h (b i)) ⟨i, rfl⟩

private lemma p20_blockMap {n p : ℕ} (b : Fin n → Fin p) (κ κ' : Fin n → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (E : ∀ β, Matrix (RealQT.BlockSpace κ b β) (RealQT.BlockSpace κ b β) ℂ →
      Matrix (RealQT.BlockSpace κ' b β) (RealQT.BlockSpace κ' b β) ℂ)
    (S : ∀ β, Matrix (RealQT.BlockSpace (fun i => Fin 2 × κ i) b β)
        (RealQT.BlockSpace (fun i => Fin 2 × κ i) b β) ℝ →
      Matrix (RealQT.BlockSpace (fun i => Fin 2 × κ' i) b β)
        (RealQT.BlockSpace (fun i => Fin 2 × κ' i) b β) ℝ)
    (hP : ∀ β (a c : RealQT.BlockSpace κ b β)
        (x' y' : RealQT.BlockSpace (fun i => Fin 2 × κ' i) b β),
      ∑ u, ∑ v, ((p20W (fun i : {i // b i = β} => κ i.1))ᴴ * Matrix.single a c (1 : ℂ) *
          p20W (fun i : {i // b i = β} => κ i.1)) u v *
          ((S β (Matrix.single u v (1 : ℝ)) x' y' : ℝ) : ℂ) =
        ((p20W (fun i : {i // b i = β} => κ' i.1))ᴴ * E β (Matrix.single a c 1) *
          p20W (fun i : {i // b i = β} => κ' i.1)) x' y')
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    RealQT.blockMap b S (p20Φ0 n κ ρ) = p20Φ0 n κ' (RealQT.blockMap b E ρ) := by
  ext x' y'
  set σ : (∀ i, Fin 2 × κ i) → (∀ i, Fin 2 × κ i) → ℝ := fun x y =>
    ∏ β, S β (Matrix.single (fun i => x i.1) (fun i => y i.1) 1)
      (fun i => x' i.1) (fun i => y' i.1) with hσ
  set w : (∀ i, Fin 2 × κ i) → (∀ i, Fin 2 × κ i) → ℂ := fun x y =>
    star (p20ph (fun i => (x i).1)) * p20ph (fun i => (y i).1) *
      ρ (fun i => (x i).2) (fun i => (y i).2) with hw
  -- the block-wise rewriting for fixed `a c`
  have hblock : ∀ a c : (∀ i, κ i),
      star (p20ph (fun i => (x' i).1)) * p20ph (fun i => (y' i).1) *
        ∏ β, E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1)
          (fun i => (x' i.1).2) (fun i => (y' i.1).2) =
      ∑ x : (∀ i, Fin 2 × κ i), ∑ y : (∀ i, Fin 2 × κ i),
        star (p20ph (fun i => (x i).1)) * p20ph (fun i => (y i).1) *
          ((if (fun i => (x i).2) = a then (1 : ℂ) else 0) *
            (if (fun i => (y i).2) = c then (1 : ℂ) else 0)) * ((σ x y : ℝ) : ℂ) := by
    intro a c
    have h1 : ∀ β, ((p20W (fun i : {i // b i = β} => κ' i.1))ᴴ *
        E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1) *
        p20W (fun i : {i // b i = β} => κ' i.1)) (fun i => x' i.1) (fun i => y' i.1) =
        star (p20ph (fun i : {i // b i = β} => (x' i.1).1)) *
          p20ph (fun i : {i // b i = β} => (y' i.1).1) *
          E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1)
            (fun i => (x' i.1).2) (fun i => (y' i.1).2) := fun β => p20WρW _ _ _ _
    have h3 : ∀ β, ((p20W (fun i : {i // b i = β} => κ' i.1))ᴴ *
        E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1) *
        p20W (fun i : {i // b i = β} => κ' i.1)) (fun i => x' i.1) (fun i => y' i.1) =
        ∑ u : RealQT.BlockSpace (fun i => Fin 2 × κ i) b β,
          ∑ v : RealQT.BlockSpace (fun i => Fin 2 × κ i) b β,
          star (p20ph (fun i => (u i).1)) * p20ph (fun i => (v i).1) *
            ((if (fun i => (u i).2) = (fun i : {i // b i = β} => a i.1) then (1 : ℂ) else 0) *
              (if (fun i => (v i).2) = (fun i : {i // b i = β} => c i.1) then (1 : ℂ) else 0)) *
            ((S β (Matrix.single u v (1 : ℝ)) (fun i => x' i.1) (fun i => y' i.1) : ℝ) : ℂ) := by
      intro β
      rw [← hP β]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      rw [p20WρW]
      congr 1
      simp only [Matrix.single_apply]
      split_ifs <;> simp_all
    have h2 : star (p20ph (fun i => (x' i).1)) * p20ph (fun i => (y' i).1) *
        ∏ β, E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1)
          (fun i => (x' i.1).2) (fun i => (y' i.1).2) =
        ∏ β, ((p20W (fun i : {i // b i = β} => κ' i.1))ᴴ *
          E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1) *
          p20W (fun i : {i // b i = β} => κ' i.1)) (fun i => x' i.1) (fun i => y' i.1) := by
      simp only [h1, Finset.prod_mul_distrib, ← star_prod]
      rw [p20ph_blocks b (fun i => (x' i).1), p20ph_blocks b (fun i => (y' i).1)]
    rw [h2]
    simp only [h3]
    -- product of double sums = double sum of products
    have hs1 := p20_sum_blocks b (X := fun i => Fin 2 × κ i) (fun β u =>
      ∑ v : RealQT.BlockSpace (fun i => Fin 2 × κ i) b β,
        star (p20ph (fun i => (u i).1)) * p20ph (fun i => (v i).1) *
          ((if (fun i => (u i).2) = (fun i : {i // b i = β} => a i.1) then (1 : ℂ) else 0) *
            (if (fun i => (v i).2) = (fun i : {i // b i = β} => c i.1) then (1 : ℂ) else 0)) *
          ((S β (Matrix.single u v (1 : ℝ)) (fun i => x' i.1) (fun i => y' i.1) : ℝ) : ℂ))
    rw [← hs1]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hs2 := p20_sum_blocks b (X := fun i => Fin 2 × κ i) (fun β v =>
        star (p20ph (fun i : {i // b i = β} => (x i.1).1)) * p20ph (fun i => (v i).1) *
          ((if (fun i : {i // b i = β} => (x i.1).2) = (fun i : {i // b i = β} => a i.1)
            then (1 : ℂ) else 0) *
            (if (fun i => (v i).2) = (fun i : {i // b i = β} => c i.1) then (1 : ℂ) else 0)) *
          ((S β (Matrix.single (fun i => x i.1) v (1 : ℝ)) (fun i => x' i.1)
            (fun i => y' i.1) : ℝ) : ℂ))
    rw [← hs2]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [p20ph_blocks b (fun i => (x i).1), p20ph_blocks b (fun i => (y i).1),
      p20_ind_blocks b (fun i => (x i).2) a, p20_ind_blocks b (fun i => (y i).2) c, hσ]
    simp only [Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
  -- assemble
  have hmain : ∑ x : (∀ i, Fin 2 × κ i), ∑ y : (∀ i, Fin 2 × κ i), w x y * ((σ x y : ℝ) : ℂ) =
      star (p20ph (fun i => (x' i).1)) * p20ph (fun i => (y' i).1) *
        RealQT.blockMap b E ρ (fun i => (x' i).2) (fun i => (y' i).2) := by
    have hpt : ∀ x y : (∀ i, Fin 2 × κ i), w x y * ((σ x y : ℝ) : ℂ) =
        ∑ a : (∀ i, κ i), ∑ c : (∀ i, κ i), ρ a c * (star (p20ph (fun i => (x i).1)) *
          p20ph (fun i => (y i).1) * ((if (fun i => (x i).2) = a then (1 : ℂ) else 0) *
            (if (fun i => (y i).2) = c then (1 : ℂ) else 0)) * ((σ x y : ℝ) : ℂ)) := by
      intro x y
      rw [Finset.sum_eq_single (fun i => (x i).2)]
      · rw [Finset.sum_eq_single (fun i => (y i).2)]
        · simp only [hw, if_true, mul_one]
          ring
        · intro c _ hc
          simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro c _
        simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have swap4 : ∀ G : (∀ i, Fin 2 × κ i) → (∀ i, Fin 2 × κ i) → (∀ i, κ i) → (∀ i, κ i) → ℂ,
        ∑ x, ∑ y, ∑ a, ∑ c, G x y a c = ∑ a, ∑ c, ∑ x, ∑ y, G x y a c := by
      intro G
      calc ∑ x, ∑ y, ∑ a, ∑ c, G x y a c = ∑ x, ∑ a, ∑ y, ∑ c, G x y a c :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ a, ∑ x, ∑ y, ∑ c, G x y a c := Finset.sum_comm
        _ = ∑ a, ∑ x, ∑ c, ∑ y, G x y a c :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
        _ = ∑ a, ∑ c, ∑ x, ∑ y, G x y a c := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    simp only [hpt]
    rw [swap4]
    simp only [RealQT.blockMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      RealQT.blockKron, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
    have e : star (p20ph (fun i => (x' i).1)) * p20ph (fun i => (y' i).1) *
        (ρ a c * ∏ β, E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1)
          (fun i => (x' i.1).2) (fun i => (y' i.1).2)) =
        ρ a c * (star (p20ph (fun i => (x' i).1)) * p20ph (fun i => (y' i).1) *
          ∏ β, E β (Matrix.single (fun i => a i.1) (fun i => c i.1) 1)
            (fun i => (x' i.1).2) (fun i => (y' i.1).2)) := by ring
    rw [e, hblock, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
  -- real parts
  have hL : RealQT.blockMap b S (p20Φ0 n κ ρ) x' y' =
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : (∀ i, Fin 2 × κ i), ∑ y : (∀ i, Fin 2 × κ i),
        w x y * ((σ x y : ℝ) : ℂ)).re := by
    simp only [RealQT.blockMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      RealQT.blockKron, Matrix.of_apply, Complex.re_sum, Complex.re_mul_ofReal, Finset.mul_sum,
      p20Φ0, hw, hσ]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  rw [hL, hmain]
  rfl

/-! ### Per-block hypothesis for real block channels -/

private lemma p20Sne_add {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (hadd : ∀ X Y, E (X + Y) = E X + E Y) (Y Y' : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    p20Sne κin κout E (Y + Y') = p20Sne κin κout E Y + p20Sne κin κout E Y' := by
  unfold p20Sne
  have h1 : (Y + Y').map (fun r : ℝ => (r : ℂ)) =
      Y.map (fun r : ℝ => (r : ℂ)) + Y'.map (fun r : ℝ => (r : ℂ)) := by
    ext x y; simp
  rw [h1, Matrix.mul_add, Matrix.add_mul, hadd, Matrix.mul_add, Matrix.add_mul]
  have h2 : ∀ A B : Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℂ,
      (A + B).map Complex.re = A.map Complex.re + B.map Complex.re := by
    intro A B; ext x y; simp
  rw [h2, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
  rw [smul_add]
  have h3 : ∀ (u v w z : ℝ), (u + v - (w + z)) / (Fintype.card (∀ i, Fin 2 × κout i) : ℝ) =
      (u - w) / (Fintype.card (∀ i, Fin 2 × κout i) : ℝ) +
        (v - z) / (Fintype.card (∀ i, Fin 2 × κout i) : ℝ) := by
    intro u v w z; ring
  rw [h3, add_smul]
  abel

private lemma p20Sne_smul {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (hsmul : ∀ (c : ℂ) X, E (c • X) = c • E X) (r : ℝ)
    (Y : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    p20Sne κin κout E (r • Y) = r • p20Sne κin κout E Y := by
  unfold p20Sne
  have h1 : (r • Y).map (fun r : ℝ => (r : ℂ)) = (r : ℂ) • Y.map (fun r : ℝ => (r : ℂ)) := by
    ext x y; simp
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, hsmul, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : ∀ A : Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℂ,
      ((r : ℂ) • A).map Complex.re = r • A.map Complex.re := by
    intro A; ext x y; simp
  rw [h2, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `S` as an `ℝ`-linear map. -/
private noncomputable def p20SneL {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (hadd : ∀ X Y, E (X + Y) = E X + E Y) (hsmul : ∀ (c : ℂ) X, E (c • X) = c • E X) :
    Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ →ₗ[ℝ]
      Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℝ where
  toFun := p20Sne κin κout E
  map_add' := p20Sne_add κin κout E hadd
  map_smul' := p20Sne_smul κin κout E hsmul

private lemma p20_linear_of_CPTP {ι ι' : Type} [Fintype ι] [Fintype ι']
    (E : Matrix ι ι ℂ → Matrix ι' ι' ℂ) (hE : RealQT.IsCPTP E) :
    (∀ X Y, E (X + Y) = E X + E Y) ∧ (∀ (c : ℂ) X, E (c • X) = c • E X) := by
  obtain ⟨⟨r, K, hK⟩, -⟩ := hE
  refine ⟨fun X Y => ?_, fun c X => ?_⟩
  · rw [hK, hK, hK, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_add, Matrix.add_mul]
  · rw [hK, hK, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The per-block identity in matrix-unit form. -/
private lemma p20_hP {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (hE : RealQT.IsCPTP E) (a c : ∀ i, κin i) (x' y' : ∀ i, Fin 2 × κout i) :
    ∑ u, ∑ v, ((p20W κin)ᴴ * Matrix.single a c (1 : ℂ) * p20W κin) u v *
        ((p20S κin κout E (Matrix.single u v (1 : ℝ)) x' y' : ℝ) : ℂ) =
      ((p20W κout)ᴴ * E (Matrix.single a c 1) * p20W κout) x' y' := by
  obtain ⟨hadd, hsmul⟩ := p20_linear_of_CPTP E hE
  by_cases hF : IsEmpty F
  · rw [p20S_e κin κout E hF]
    haveI := hF
    have hu : ∀ (X : F → Type) (z z' : ∀ i, X i), z = z' := fun X z z' => funext (fun i => hF.elim i)
    rw [Fintype.sum_unique, Fintype.sum_unique, p20WρW, p20WρW]
    simp only [p20Se, Matrix.single_apply]
    have hph : ∀ (s : F → Fin 2), p20ph s = 1 := fun s => by simp [p20ph]
    simp only [hph, star_one, one_mul]
    rw [if_pos ⟨hu _ _ _, hu _ _ _⟩, if_pos ⟨hu _ _ _, hu _ _ _⟩]
    simp only [Complex.ofReal_one, mul_one]
    -- trace preservation on a one-dimensional space
    have htp := hE.2 (Matrix.single a c 1)
    rw [Matrix.trace, Matrix.trace, Fintype.sum_unique, Fintype.sum_unique] at htp
    simp only [Matrix.diag, Matrix.single_apply] at htp
    rw [if_pos ⟨hu _ _ _, hu _ _ _⟩] at htp
    rw [hu _ (fun i => (x' i).2) default, hu _ (fun i => (y' i).2) default]
    exact htp.symm
  · have : Nonempty F := not_isEmpty_iff.mp hF
    rw [p20S_ne κin κout E hF]
    have hb := p20S_block κin κout E hadd hsmul (Matrix.single a c 1)
    rw [p20S_ne κin κout E hF] at hb
    set C := (p20W κin)ᴴ * Matrix.single a c (1 : ℂ) * p20W κin with hC
    have hre : C.map Complex.re = ∑ u, ∑ v, (C u v).re • Matrix.single u v (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (C.map Complex.re)]
      simp only [Matrix.map_apply, Matrix.smul_single, smul_eq_mul, mul_one]
    have him : C.map Complex.im = ∑ u, ∑ v, (C u v).im • Matrix.single u v (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (C.map Complex.im)]
      simp only [Matrix.map_apply, Matrix.smul_single, smul_eq_mul, mul_one]
    have hL : ∀ Y, p20Sne κin κout E Y = p20SneL κin κout E hadd hsmul Y := fun Y => rfl
    rw [← hb]
    simp only [hL, hre, him, map_sum, map_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    have hcu : C u v = ((C u v).re : ℂ) + Complex.I * ((C u v).im : ℂ) := by
      apply Complex.ext <;> simp
    rw [hcu]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    ring

/-! ### Complete positivity and trace preservation of the real block channel -/

private lemma p20_re_sandwich2 {m n : Type} [Fintype n] (A : Matrix m n ℂ) (Y : Matrix n n ℝ) :
    (A * Y.map (fun r : ℝ => (r : ℂ)) * Aᴴ).map Complex.re =
      A.map Complex.re * Y * (A.map Complex.re)ᵀ + A.map Complex.im * Y * (A.map Complex.im)ᵀ := by
  ext x y
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun w _ => ?_))
  simp [Complex.mul_re, Complex.mul_im]
  try ring

private lemma p20_ofReal_mul {m n o : Type} [Fintype n] (P : Matrix m n ℝ) (R : Matrix n o ℝ) :
    (P * R).map (fun r : ℝ => (r : ℂ)) =
      P.map (fun r : ℝ => (r : ℂ)) * R.map (fun r : ℝ => (r : ℂ)) := by
  ext x y; simp [Matrix.mul_apply]

private lemma p20Q_c {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    (p20Q κ).map (fun r : ℝ => (r : ℂ)) =
      (((2 : ℂ) ^ Fintype.card F)⁻¹) •
        ((p20W κ)ᴴ * p20W κ + (p20W κ)ᵀ * (p20W κ).map (starRingEnd ℂ)) := by
  unfold p20Q
  have hsm : ∀ (c : ℝ) (M : Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ),
      (c • M).map (fun r : ℝ => (r : ℂ)) = (c : ℂ) • M.map (fun r : ℝ => (r : ℂ)) := by
    intro c M; ext x y; simp
  rw [hsm, p20_map_re_ofReal, p20_conj_mul, p20_conj_conjT, smul_smul]
  congr 1
  push_cast
  field_simp

private lemma p20Q_symm {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] : (p20Q κ)ᵀ = p20Q κ := by
  unfold p20Q
  ext x y
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp [Complex.mul_re]
  try ring

private lemma p20Q_idem {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] : p20Q κ * p20Q κ = p20Q κ := by
  have hinj : Function.Injective (fun M : Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ =>
      M.map (fun r : ℝ => (r : ℂ))) := by
    intro M N h
    ext x y
    have := congrFun (congrFun h x) y
    simpa using this
  apply hinj
  simp only
  rw [p20_ofReal_mul, p20Q_c]
  set W := p20W κ
  have h1 : W * Wᴴ = ((2 : ℂ) ^ Fintype.card F) • 1 := p20W_mul_conjT κ
  have h2 : W * Wᵀ = 0 := p20W_mul_T κ
  have h3 : W.map (starRingEnd ℂ) * Wᴴ = 0 := by
    have : W.map (starRingEnd ℂ) * Wᴴ = (W * Wᵀ).map (starRingEnd ℂ) := by
      rw [p20_conj_mul]
      congr 1
      try (ext x y; simp [Matrix.conjTranspose_apply])
    rw [this, h2]; ext x y; simp
  have h4 : W.map (starRingEnd ℂ) * Wᵀ = ((2 : ℂ) ^ Fintype.card F) • 1 := by
    have : W.map (starRingEnd ℂ) * Wᵀ = (W * Wᴴ).map (starRingEnd ℂ) := by
      rw [p20_conj_mul, p20_conj_conjT]
    rw [this, h1]
    ext x y
    simp [Matrix.one_apply]
    split_ifs
    · have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      rw [map_pow, h2c]
    · simp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have e1 : Wᴴ * W * (Wᴴ * W) = ((2 : ℂ) ^ Fintype.card F) • (Wᴴ * W) := by
    calc Wᴴ * W * (Wᴴ * W) = Wᴴ * (W * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp
  have e2 : Wᴴ * W * (Wᵀ * W.map (starRingEnd ℂ)) = 0 := by
    calc Wᴴ * W * (Wᵀ * W.map (starRingEnd ℂ)) = Wᴴ * (W * Wᵀ) * W.map (starRingEnd ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2]; simp
  have e3 : Wᵀ * W.map (starRingEnd ℂ) * (Wᴴ * W) = 0 := by
    calc Wᵀ * W.map (starRingEnd ℂ) * (Wᴴ * W) = Wᵀ * (W.map (starRingEnd ℂ) * Wᴴ) * W := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h3]; simp
  have e4 : Wᵀ * W.map (starRingEnd ℂ) * (Wᵀ * W.map (starRingEnd ℂ)) =
      ((2 : ℂ) ^ Fintype.card F) • (Wᵀ * W.map (starRingEnd ℂ)) := by
    calc Wᵀ * W.map (starRingEnd ℂ) * (Wᵀ * W.map (starRingEnd ℂ)) =
        Wᵀ * (W.map (starRingEnd ℂ) * Wᵀ) * W.map (starRingEnd ℂ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4]; simp
  rw [e1, e2, e3, e4, zero_add, add_zero, ← smul_add, smul_smul]
  congr 1
  have h2ne : (2 : ℂ) ^ Fintype.card F ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

private lemma p20_trace_conj {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    ((p20W κ)ᴴ * M * p20W κ).trace = (2 : ℂ) ^ Fintype.card F * M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, p20W_mul_conjT]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma p20_single_sandwich {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (l : m) (j : n) (M : Matrix n n ℝ) :
    Matrix.single l j (1 : ℝ) * M * (Matrix.single l j (1 : ℝ))ᵀ = M j j • Matrix.single l l 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hx : l = x <;> by_cases hy : l = y
  · subst hx; subst hy
    simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
  · simp [hy]
  · simp [hx]
  · simp [hx]

private lemma p20S_CPTP {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (hE : RealQT.IsCPTP E) : RealQT.IsCPTP (p20S κin κout E) := by
  by_cases hF : IsEmpty F
  · rw [p20S_e κin κout E hF]
    have := hF
    have hu : ∀ z z' : (∀ i, Fin 2 × κin i), z = z' := fun z z' => funext (fun i => (hF.false i).elim)
    refine ⟨⟨1, fun _ => Matrix.of (fun _ _ => (1 : ℝ)), fun Y => ?_⟩, fun Y => ?_⟩
    · ext x' y'
      simp only [p20Se, Fin.sum_univ_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_trivial, one_mul, mul_one, Fintype.sum_unique]
      congr 1 <;> apply hu
    · simp only [Matrix.trace, Matrix.diag, p20Se, Fintype.sum_unique]
      congr 1 <;> apply hu
  · have : Nonempty F := not_isEmpty_iff.mp hF
    rw [p20S_ne κin κout E hF]
    obtain ⟨⟨r, K, hK⟩, hTP⟩ := hE
    set N : ℝ := (Fintype.card (∀ i, Fin 2 × κout i) : ℝ) with hN
    set c₁ : ℝ := 2 * ((4 : ℝ) ^ Fintype.card F)⁻¹ with hc₁
    have hc₁pos : 0 ≤ c₁ := by positivity
    set P' : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ := 1 - p20Q κin with hP'
    have hP'T : P'ᵀ = P' := by rw [hP', Matrix.transpose_sub, Matrix.transpose_one, p20Q_symm]
    have hP'P' : P' * P' = P' := by
      rw [hP', Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, p20Q_idem]
      abel
    set A : Fin r → Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κin i) ℂ :=
      fun k => (p20W κout)ᴴ * K k * p20W κin with hA
    let T := (Fin r ⊕ Fin r) ⊕ ((∀ i, Fin 2 × κout i) × (∀ i, Fin 2 × κin i))
    let Kf : T → Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κin i) ℝ := fun τ =>
      match τ with
      | Sum.inl (Sum.inl k) => Real.sqrt c₁ • (A k).map Complex.re
      | Sum.inl (Sum.inr k) => Real.sqrt c₁ • (A k).map Complex.im
      | Sum.inr (l, j) => (Real.sqrt N)⁻¹ • (Matrix.single l j (1 : ℝ) * P')
    have hKraus : ∀ Y, p20Sne κin κout E Y = ∑ τ : T, Kf τ * Y * (Kf τ)ᴴ := by
      intro Y
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Kf, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hs1 : Real.sqrt c₁ * Real.sqrt c₁ = c₁ := Real.mul_self_sqrt hc₁pos
      have hs2 : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = N⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      rw [hs1, hs2]
      -- first part
      have hfirst : (p20W κout)ᴴ * E (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ) *
          p20W κout = ∑ k, A k * Y.map (fun r : ℝ => (r : ℂ)) * (A k)ᴴ := by
        rw [hK, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hre_sum : (∑ k, A k * Y.map (fun r : ℝ => (r : ℂ)) * (A k)ᴴ).map Complex.re =
          ∑ k, (A k * Y.map (fun r : ℝ => (r : ℂ)) * (A k)ᴴ).map Complex.re := by
        ext x y; simp [Matrix.sum_apply, Complex.re_sum]
      -- second part
      have hsecond : ∑ l : (∀ i, Fin 2 × κout i), ∑ j : (∀ i, Fin 2 × κin i),
          (Matrix.single l j (1 : ℝ) * P') * Y *
          (Matrix.single l j (1 : ℝ) * P')ᵀ = (Y.trace - (p20Q κin * Y).trace) • 1 := by
        have e1 : ∀ (l : ∀ i, Fin 2 × κout i) (j : ∀ i, Fin 2 × κin i),
            (Matrix.single l j (1 : ℝ) * P') * Y * (Matrix.single l j (1 : ℝ) * P')ᵀ =
            (P' * Y * P') j j • Matrix.single l l (1 : ℝ) := by
          intro l j
          rw [Matrix.transpose_mul, hP'T]
          have : Matrix.single l j (1 : ℝ) * P' * Y * (P' * (Matrix.single l j (1 : ℝ))ᵀ) =
              Matrix.single l j (1 : ℝ) * (P' * Y * P') * (Matrix.single l j (1 : ℝ))ᵀ := by
            simp only [Matrix.mul_assoc]
          rw [this, p20_single_sandwich]
        have htr : ∑ j : (∀ i, Fin 2 × κin i), (P' * Y * P') j j =
            Y.trace - (p20Q κin * Y).trace := by
          have : ∑ j : (∀ i, Fin 2 × κin i), (P' * Y * P') j j = (P' * Y * P').trace := rfl
          rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP'P', hP', Matrix.sub_mul,
            Matrix.one_mul, Matrix.trace_sub]
        simp only [e1]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum]
        rw [← Finset.sum_smul, htr]
        congr 1
        ext x y
        rw [Matrix.sum_apply, Matrix.one_apply]
        by_cases hxy : x = y
        · subst hxy
          rw [Finset.sum_eq_single x]
          · simp
          · intro l _ hl; simp [Matrix.single_apply, hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hxy]
          apply Finset.sum_eq_zero
          intro l _
          simp only [Matrix.single_apply]
          split_ifs with h
          · exact absurd (h.1.symm.trans h.2) hxy
          · rfl
      have hsecond' : ∑ l : (∀ i, Fin 2 × κout i), ∑ j : (∀ i, Fin 2 × κin i),
          N⁻¹ • ((Matrix.single l j (1 : ℝ) * P') * Y *
          (Matrix.single l j (1 : ℝ) * P')ᵀ) = ((Y.trace - (p20Q κin * Y).trace) / N) • 1 := by
        simp only [← Finset.smul_sum]
        rw [hsecond, smul_smul]
        congr 1
        ring
      unfold p20Sne
      rw [hfirst, hre_sum, hsecond']
      simp only [p20_re_sandwich2, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
      rfl
    refine ⟨⟨Fintype.card T, fun k => Kf ((Fintype.equivFin T).symm k), fun Y => ?_⟩, fun Y => ?_⟩
    · rw [hKraus]
      exact (Equiv.sum_comp (Fintype.equivFin T).symm (fun τ => Kf τ * Y * (Kf τ)ᴴ)).symm
    · -- trace preservation
      have hT : (((p20W κout)ᴴ * E (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ) *
          p20W κout).map Complex.re).trace = (2 : ℝ) ^ Fintype.card F *
            ((((p20W κin)ᴴ * p20W κin).map Complex.re) * Y).trace := by
        have e1 : ∀ M : Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℂ,
            (M.map Complex.re).trace = M.trace.re := fun M => by
          simp [Matrix.trace, Complex.re_sum]
        rw [e1, p20_trace_conj, hTP, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        rw [show (2 : ℂ) ^ Fintype.card F = (((2 : ℝ) ^ Fintype.card F : ℝ) : ℂ) by push_cast; ring,
          Complex.re_ofReal_mul]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      by_cases hN0 : Fintype.card (∀ i, Fin 2 × κout i) = 0
      · have hout : IsEmpty (∀ i, Fin 2 × κout i) := Fintype.card_eq_zero_iff.mp hN0
        have hin : IsEmpty (∀ i, Fin 2 × κin i) := by
          by_contra hne
          rw [not_isEmpty_iff] at hne
          obtain ⟨z⟩ := hne
          have hout' : IsEmpty (∀ i, κout i) := ⟨fun w => hout.false (fun i => (0, w i))⟩
          have h1 := hTP (Matrix.single (fun i => (z i).2) (fun i => (z i).2) 1)
          rw [Matrix.trace_single_eq_same] at h1
          have h0 : (E (Matrix.single (fun i => (z i).2) (fun i => (z i).2) 1)).trace = 0 := by
            simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]
          rw [h0] at h1
          exact zero_ne_one h1
        simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]
      · unfold p20Sne
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, hT,
          smul_eq_mul, smul_eq_mul]
        have hNpos : (Fintype.card (∀ i, Fin 2 × κout i) : ℝ) ≠ 0 := by exact_mod_cast hN0
        have hQ : (p20Q κin * Y).trace =
            2 * ((2 : ℝ) ^ Fintype.card F)⁻¹ * ((((p20W κin)ᴴ * p20W κin).map Complex.re) * Y).trace := by
          unfold p20Q
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [hQ]
        have h4 : (4 : ℝ) ^ Fintype.card F = (2 : ℝ) ^ Fintype.card F * (2 : ℝ) ^ Fintype.card F := by
          rw [← mul_pow]; norm_num
        rw [h4]
        field_simp
        ring

/-! ### Covariance of the real block channel -/

private lemma p20_sum_prodR {R : Type} [CommSemiring R] {F : Type} [Fintype F] [DecidableEq F]
    {X : F → Type} [∀ i, Fintype (X i)] (f : ∀ i, X i → R) :
    ∑ x : (∀ i, X i), ∏ i, f i (x i) = ∏ i, ∑ y, f i y := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private lemma p20_kron_mul {R : Type} [CommSemiring R] {F : Type} [Fintype F] [DecidableEq F]
    {κ : F → Type} [∀ i, Fintype (κ i)] (M N : ∀ i, Matrix (κ i) (κ i) R) :
    kronPi M * kronPi N = kronPi (fun i => M i * N i) := by
  ext x y
  simp only [Matrix.mul_apply, kronPi, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact p20_sum_prodR (fun i z => M i (x i) z * N i z (y i))

private lemma p20_kron_one {R : Type} [CommSemiring R] {F : Type} [Fintype F]
    {κ : F → Type} [∀ i, DecidableEq (κ i)] :
    kronPi (fun i => (1 : Matrix (κ i) (κ i) R)) = 1 := by
  ext x y
  simp only [kronPi, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma p20_G_orth {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (U : ∀ i, Matrix (κ i) (κ i) ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (κ i) ℂ) :
    (kronPi (fun i => RealQT.stdMap (U i)))ᵀ * kronPi (fun i => RealQT.stdMap (U i)) = 1 ∧
    kronPi (fun i => RealQT.stdMap (U i)) * (kronPi (fun i => RealQT.stdMap (U i)))ᵀ = 1 := by
  rw [p20_kron_transpose]
  constructor
  · rw [p20_kron_mul]
    have : ∀ i, (RealQT.stdMap (U i))ᵀ * RealQT.stdMap (U i) = 1 := by
      intro i
      rw [← rt8_conjTranspose, ← rt8_mul, ← Matrix.star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem (hU i), rt8_one]
    simp only [this]
    exact p20_kron_one
  · rw [p20_kron_mul]
    have : ∀ i, RealQT.stdMap (U i) * (RealQT.stdMap (U i))ᵀ = 1 := by
      intro i
      rw [← rt8_conjTranspose, ← rt8_mul, ← Matrix.star_eq_conjTranspose,
        Unitary.mul_star_self_of_mem (hU i), rt8_one]
    simp only [this]
    exact p20_kron_one

private lemma p20_U_unitary {F : Type} [Fintype F] [DecidableEq F] (κ : F → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (U : ∀ i, Matrix (κ i) (κ i) ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (κ i) ℂ) :
    (kronPi U)ᴴ * kronPi U = 1 := by
  rw [p20_kron_conjT, p20_kron_mul]
  have : ∀ i, (U i)ᴴ * U i = 1 := fun i => by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem (hU i)
  simp only [this]
  exact p20_kron_one

private lemma p20S_cov {F : Type} [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (Uin : ∀ i, Matrix (κin i) (κin i) ℂ) (Uout : ∀ i, Matrix (κout i) (κout i) ℂ)
    (hUin : ∀ i, Uin i ∈ Matrix.unitaryGroup (κin i) ℂ)
    (hUout : ∀ i, Uout i ∈ Matrix.unitaryGroup (κout i) ℂ)
    (hcov : ∀ Y, E (kronPi Uin * Y * star (kronPi Uin)) = kronPi Uout * E Y * star (kronPi Uout))
    (Y : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    p20S κin κout E (kronPi (fun i => RealQT.stdMap (Uin i)) * Y *
        (kronPi (fun i => RealQT.stdMap (Uin i)))ᵀ) =
      kronPi (fun i => RealQT.stdMap (Uout i)) * p20S κin κout E Y *
        (kronPi (fun i => RealQT.stdMap (Uout i)))ᵀ := by
  set Gi := kronPi (fun i => RealQT.stdMap (Uin i)) with hGi
  set Go := kronPi (fun i => RealQT.stdMap (Uout i)) with hGo
  by_cases hF : IsEmpty F
  · rw [p20S_e κin κout E hF]
    have := hF
    have hGi1 : ∀ x y, Gi x y = 1 := fun x y => by simp [hGi, kronPi]
    have hGo1 : ∀ x y, Go x y = 1 := fun x y => by simp [hGo, kronPi]
    ext x' y'
    simp only [p20Se, Matrix.mul_apply, Matrix.transpose_apply, hGi1, hGo1, one_mul, mul_one,
      Fintype.sum_unique]
    congr 1 <;> exact funext (fun i => (hF.false i).elim)
  · have : Nonempty F := not_isEmpty_iff.mp hF
    rw [p20S_ne κin κout E hF]
    obtain ⟨hGiT, hGiT'⟩ := p20_G_orth κin Uin hUin
    obtain ⟨hGoT, hGoT'⟩ := p20_G_orth κout Uout hUout
    unfold p20Sne
    -- the channel part
    have hWi : p20W κin * Gi.map (fun r : ℝ => (r : ℂ)) = kronPi Uin * p20W κin :=
      p20W_stdMap κin Uin
    have hWiT : Giᵀ.map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ = (p20W κin)ᴴ * star (kronPi Uin) := by
      have h := congrArg Matrix.conjTranspose hWi
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, p20_map_ofReal_conjT,
        ← Matrix.star_eq_conjTranspose (kronPi Uin)] at h
    have hin : p20W κin * (Gi * Y * Giᵀ).map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ =
        kronPi Uin * (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ) *
          star (kronPi Uin) := by
      rw [p20_ofReal_mul, p20_ofReal_mul]
      calc p20W κin * (Gi.map (fun r : ℝ => (r : ℂ)) * Y.map (fun r : ℝ => (r : ℂ)) *
            Giᵀ.map (fun r : ℝ => (r : ℂ))) * (p20W κin)ᴴ
          = (p20W κin * Gi.map (fun r : ℝ => (r : ℂ))) * Y.map (fun r : ℝ => (r : ℂ)) *
            (Giᵀ.map (fun r : ℝ => (r : ℂ)) * (p20W κin)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWi, hWiT]; simp only [Matrix.mul_assoc]
    have hGWo := p20_GWct κout Uout
    have hWoG : (kronPi Uout)ᴴ * p20W κout = p20W κout * Goᵀ.map (fun r : ℝ => (r : ℂ)) := by
      have h := congrArg Matrix.conjTranspose hGWo
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        p20_map_ofReal_conjT] at h
      exact h.symm
    have hout : (p20W κout)ᴴ * (kronPi Uout * E (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) *
        (p20W κin)ᴴ) * star (kronPi Uout)) * p20W κout =
        Go.map (fun r : ℝ => (r : ℂ)) * ((p20W κout)ᴴ * E (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) *
          (p20W κin)ᴴ) * p20W κout) * Goᵀ.map (fun r : ℝ => (r : ℂ)) := by
      rw [Matrix.star_eq_conjTranspose]
      calc (p20W κout)ᴴ * (kronPi Uout * E (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) *
            (p20W κin)ᴴ) * (kronPi Uout)ᴴ) * p20W κout
          = ((p20W κout)ᴴ * kronPi Uout) * E (p20W κin * Y.map (fun r : ℝ => (r : ℂ)) *
            (p20W κin)ᴴ) * ((kronPi Uout)ᴴ * p20W κout) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hGWo, hWoG]; simp only [Matrix.mul_assoc]; rfl
    rw [hin, hcov, hout, ← p20_re_sandwich]
    -- the trace part
    have htr1 : (Gi * Y * Giᵀ).trace = Y.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGiT, Matrix.one_mul]
    have hQG : Giᵀ * p20Q κin * Gi = p20Q κin := by
      unfold p20Q
      rw [Matrix.mul_smul, Matrix.smul_mul, p20_re_sandwich]
      congr 1
      congr 1
      have e : Giᵀ.map (fun r : ℝ => (r : ℂ)) * ((p20W κin)ᴴ * p20W κin) *
          Gi.map (fun r : ℝ => (r : ℂ)) =
          (p20W κin * Gi.map (fun r : ℝ => (r : ℂ)))ᴴ * (p20W κin * Gi.map (fun r : ℝ => (r : ℂ))) := by
        rw [Matrix.conjTranspose_mul, p20_map_ofReal_conjT]
        simp only [Matrix.mul_assoc]
      rw [e, hWi, Matrix.conjTranspose_mul]
      calc (p20W κin)ᴴ * (kronPi Uin)ᴴ * (kronPi Uin * p20W κin)
          = (p20W κin)ᴴ * ((kronPi Uin)ᴴ * kronPi Uin) * p20W κin := by simp only [Matrix.mul_assoc]
        _ = (p20W κin)ᴴ * p20W κin := by rw [p20_U_unitary κin Uin hUin, Matrix.mul_one]
    have htr2 : (p20Q κin * (Gi * Y * Giᵀ)).trace = (p20Q κin * Y).trace := by
      have : p20Q κin * (Gi * Y * Giᵀ) = (p20Q κin * Gi) * Y * Giᵀ := by
        simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQG]
    rw [htr1, htr2]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hGoT']

/-! ### The channel-map family -/

open Classical in
/-- The family of real block channels, with classical instances. -/
private noncomputable def p20ΦE : RealQT.ChannelMapFamily := fun F κin κout E =>
  if h : Finite F ∧ (∀ i, Finite (κin i)) ∧ (∀ i, Finite (κout i)) then
    @p20S F (@Fintype.ofFinite F h.1) (Classical.decEq F) κin κout
      (fun i => @Fintype.ofFinite _ (h.2.1 i)) (fun i => Classical.decEq _)
      (fun i => @Fintype.ofFinite _ (h.2.2 i)) (fun i => Classical.decEq _) E
  else fun _ => 0

private lemma p20ΦE_eq (F : Type) [Fintype F] [DecidableEq F] (κin κout : F → Type)
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] [∀ i, Fintype (κout i)]
    [∀ i, DecidableEq (κout i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ) :
    p20ΦE F κin κout E = p20S κin κout E := by
  have h : Finite F ∧ (∀ i, Finite (κin i)) ∧ (∀ i, Finite (κout i)) :=
    ⟨inferInstance, fun i => inferInstance, fun i => inferInstance⟩
  unfold p20ΦE
  rw [dif_pos h]
  congr 1 <;> (try apply Subsingleton.elim) <;> (try (funext i; apply Subsingleton.elim))

/-! ### Main theorem -/

private lemma p20_evolve {n T : ℕ} (P : FinProtocol n T) (hQT : P.IsQT) :
    ∀ k (hk : k < T + 1), P.evolveR p20ΦE (p20Φ0 n (fun i => Fin (P.dim 0 i)) P.ρ0) k hk =
      p20Φ0 n (fun i => Fin (P.dim ⟨k, hk⟩ i)) (P.evolveC k hk) := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    simp only [FinProtocol.evolveR, FinProtocol.evolveC]
    rw [ih (by omega)]
    apply p20_blockMap
    intro β a c x' y'
    rw [p20ΦE_eq]
    exact p20_hP _ _ _ (hQT.2.1 _ β) a c x' y'

/-- **Proposition 20**. -/
theorem solution :
    ∃ (Φ0 : (n : ℕ) → (κ : Fin n → Type) →
          Matrix (∀ i, κ i) (∀ i, κ i) ℂ → Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (ΦF : (κ : Type) → Matrix κ κ ℂ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
      (ΦE : RealQT.ChannelMapFamily),
      (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
          (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ),
          RealQT.IsDensity ρ → RealQT.IsDensity (Φ0 n κ ρ)) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (α : Type) [Fintype α] (E : α → Matrix κ κ ℂ),
          RealQT.IsPOVM E → RealQT.IsPOVM (fun a => ΦF κ (E a))) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] (κin κout : F → Type)
          [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]
          [∀ i, Fintype (κout i)] [∀ i, DecidableEq (κout i)]
          (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ),
          RealQT.IsCPTP E → RealQT.IsCPTP (ΦE F κin κout E)) ∧
      (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
          (G : Type) [Group G] (U : ∀ i, G →* Matrix.unitaryGroup (κ i) ℂ)
          (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ), RealQT.IsDensity ρ →
          (∀ g, kronPi (fun i => (U i g : Matrix (κ i) (κ i) ℂ)) * ρ *
              star (kronPi (fun i => (U i g : Matrix (κ i) (κ i) ℂ))) = ρ) →
          ∀ g, kronPi (fun i => RealQT.stdMap (U i g : Matrix (κ i) (κ i) ℂ)) * Φ0 n κ ρ *
              (kronPi (fun i => RealQT.stdMap (U i g : Matrix (κ i) (κ i) ℂ)))ᵀ = Φ0 n κ ρ) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : Type) [Group G]
          (U : G →* Matrix.unitaryGroup κ ℂ) (E : Matrix κ κ ℂ), RealQT.IsEffect E →
          (∀ g, (U g : Matrix κ κ ℂ) * E * star (U g : Matrix κ κ ℂ) = E) →
          ∀ g, RealQT.stdMap (U g : Matrix κ κ ℂ) * ΦF κ E *
              (RealQT.stdMap (U g : Matrix κ κ ℂ))ᵀ = ΦF κ E) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] (κin κout : F → Type)
          [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]
          [∀ i, Fintype (κout i)] [∀ i, DecidableEq (κout i)]
          (G : Type) [Group G] (Uin : ∀ i, G →* Matrix.unitaryGroup (κin i) ℂ)
          (Uout : ∀ i, G →* Matrix.unitaryGroup (κout i) ℂ)
          (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ),
          RealQT.IsCPTP E →
          (∀ g Y, E (kronPi (fun i => (Uin i g : Matrix (κin i) (κin i) ℂ)) * Y *
                star (kronPi (fun i => (Uin i g : Matrix (κin i) (κin i) ℂ)))) =
              kronPi (fun i => (Uout i g : Matrix (κout i) (κout i) ℂ)) * E Y *
                star (kronPi (fun i => (Uout i g : Matrix (κout i) (κout i) ℂ)))) →
          ∀ g Y, ΦE F κin κout E
              (kronPi (fun i => RealQT.stdMap (Uin i g : Matrix (κin i) (κin i) ℂ)) * Y *
                (kronPi (fun i => RealQT.stdMap (Uin i g : Matrix (κin i) (κin i) ℂ)))ᵀ) =
            kronPi (fun i => RealQT.stdMap (Uout i g : Matrix (κout i) (κout i) ℂ)) *
                ΦE F κin κout E Y *
              (kronPi (fun i => RealQT.stdMap (Uout i g : Matrix (κout i) (κout i) ℂ)))ᵀ) ∧
      ∀ (n T : ℕ) (P : FinProtocol n T) (G : Type) [Group G] (U : P.LocalReps G),
        P.IsQT → P.IsSuperselected U →
          ∀ (x : ∀ i, P.X i) (a : ∀ i, P.A i (x i)),
            P.rqtProb ΦE ΦF (Φ0 n (fun i => Fin (P.dim 0 i)) P.ρ0) x a = P.qtProb x a := by
  refine ⟨p20Φ0, fun κ A => RealQT.stdMap A, p20ΦE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n κ _ _ ρ hρ
    exact p20_density n κ ρ hρ
  · intro κ _ _ α _ E hE
    exact p20_povm κ α E hE
  · intro F _ _ κin κout _ _ _ _ E hE
    rw [p20ΦE_eq]
    exact p20S_CPTP κin κout E hE
  · intro n κ _ _ G _ U ρ _ hinv g
    exact p20_state_cov n κ (fun i => (U i g : Matrix (κ i) (κ i) ℂ)) ρ (hinv g)
  · intro κ _ _ G _ U E _ hinv g
    exact p20_effect_cov κ (U g : Matrix κ κ ℂ) E (hinv g)
  · intro F _ _ κin κout _ _ _ _ G _ Uin Uout E _ hcov g Y
    rw [p20ΦE_eq]
    exact p20S_cov κin κout E (fun i => (Uin i g : Matrix (κin i) (κin i) ℂ))
      (fun i => (Uout i g : Matrix (κout i) (κout i) ℂ)) (fun i => (Uin i g).2)
      (fun i => (Uout i g).2) (hcov g) Y
  · intro n T P G _ U hQT _ x a
    unfold FinProtocol.rqtProb FinProtocol.qtProb FinProtocol.finalR FinProtocol.finalC
    rw [p20_evolve P hQT T (Nat.lt_succ_self T)]
    exact p20_stat n _ (fun i => P.eff i (x i) (a i)) _
