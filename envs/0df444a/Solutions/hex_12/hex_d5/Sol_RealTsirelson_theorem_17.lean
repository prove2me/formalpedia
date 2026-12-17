-- Prove2me | solution 1 for RealTsirelson.theorem_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:25:31.877492+00:00
-- url     : https://prove2.me/submissions/0bc06b8a-bc50-4024-a46b-a9d6fd5072e2

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT
import Theorems.hex_02.hex_f8.Thm_RealTsirelson_lemma_16

open scoped Kronecker Matrix ComplexOrder

open RealTsirelson

private lemma rt17_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rt17_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rt17_apply, RealQT.I2, RealQT.J2]

private lemma rt17_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rt17_apply, RealQT.I2, RealQT.J2]

private lemma rt17_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rt17_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rt17_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rt17_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rt17_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt17_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt17_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt17_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rt17_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rt17_apply, rt17_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rt17_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rt17_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rt17_10] using this

private lemma rt17_J {ι : Type*} [DecidableEq ι] :
    RealQT.J2 ⊗ₖ (1 : Matrix ι ι ℝ) = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt17_apply]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

private lemma rt17_neg {ι : Type*} (Xc : Matrix ι ι ℂ) : RealQT.stdMap (-Xc) = -RealQT.stdMap Xc := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, rt17_apply, Complex.neg_re, Complex.neg_im]
  ring

/-- Rectangular realification `Γ(K) = I₂ ⊗ Re K + J₂ ⊗ Im K`. -/
private def rt17Γ {m n : Type*} (K : Matrix m n ℂ) : Matrix (Fin 2 × m) (Fin 2 × n) ℝ :=
  fun p q => RealQT.I2 p.1 q.1 * (K p.2 q.2).re + RealQT.J2 p.1 q.1 * (K p.2 q.2).im

private lemma rt17_sq {ι : Type*} (X : Matrix ι ι ℂ) : RealQT.stdMap X = rt17Γ X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt17_apply]
  rfl

private lemma rt17_Γmul {m n p : Type*} [Fintype n] (P : Matrix m n ℂ) (Q : Matrix n p ℂ) :
    rt17Γ (P * Q) = rt17Γ P * rt17Γ Q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt17Γ, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt17_Γct {m n : Type*} (P : Matrix m n ℂ) : rt17Γ Pᴴ = (rt17Γ P)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [rt17Γ, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

/-- Kraus conjugation commutes with realification. -/
private lemma rt17_kraus {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (X : Matrix ι ι ℂ) :
    rt17Γ K * RealQT.stdMap X * (rt17Γ K)ᵀ = RealQT.stdMap (K * X * Kᴴ) := by
  rw [rt17_sq, rt17_sq, ← rt17_Γct, ← rt17_Γmul, ← rt17_Γmul]

/-- The phase vector `u = (1, i)`. -/
private def rt17u (s : Fin 2) : ℂ := if s = 0 then 1 else Complex.I

/-- `V(e_s ⊗ e_a) = u_s e_a`. -/
private def rt17V (ι : Type*) [DecidableEq ι] : Matrix ι (Fin 2 × ι) ℂ :=
  fun a p => if p.2 = a then rt17u p.1 else 0

private lemma rt17_V_mul {ι n : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix (Fin 2 × ι) n ℂ)
    (a : ι) (p : n) : (rt17V ι * M) a p = ∑ s : Fin 2, rt17u s * M (s, a) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [rt17V]
  · intro b _ hb; simp [rt17V, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma rt17_mul_Vct {ι n : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix n (Fin 2 × ι) ℂ)
    (p : n) (b : ι) : (M * (rt17V ι)ᴴ) p b = ∑ t : Fin 2, M p (t, b) * star (rt17u t) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single b]
  · simp [rt17V, Matrix.conjTranspose_apply]
  · intro c _ hc; simp [rt17V, Matrix.conjTranspose_apply, hc]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma rt17_VctKV {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℂ) (s t : Fin 2) (a : m) (b : n) :
    ((rt17V m)ᴴ * K * rt17V n) (s, a) (t, b) = star (rt17u s) * K a b * rt17u t := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [rt17V, Matrix.conjTranspose_apply]
    · intro c _ hc
      simp [rt17V, Matrix.conjTranspose_apply, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro c _ hc
    simp [rt17V, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `V Γ(K) V† = 2K`. -/
private lemma rt17_key {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℂ) :
    rt17V m * (rt17Γ K).map (fun x => (x : ℂ)) * (rt17V n)ᴴ = (2 : ℂ) • K := by
  ext a b
  rw [rt17_mul_Vct]
  simp only [rt17_V_mul, Matrix.map_apply, rt17Γ]
  simp [Fin.sum_univ_two, rt17u, RealQT.I2, RealQT.J2]
  apply Complex.ext <;> simp <;> ring

/-- `Γ(K) − i Γ(iK) = V† K V` (as complex matrices). -/
private lemma rt17_key2 {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℂ) :
    (rt17Γ K).map (fun x => (x : ℂ)) - Complex.I • (rt17Γ (Complex.I • K)).map (fun x => (x : ℂ))
      = (rt17V m)ᴴ * K * rt17V n := by
  ext ⟨s, a⟩ ⟨t, b⟩
  rw [rt17_VctKV]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, rt17Γ, smul_eq_mul]
  fin_cases s <;> fin_cases t <;>
    simp [rt17u, RealQT.I2, RealQT.J2] <;> apply Complex.ext <;> simp <;> ring

/-- `Γ(A) = Re(V† A V)`. -/
private lemma rt17_stdMap_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    RealQT.stdMap A = ((rt17V ι)ᴴ * A * rt17V ι).map Complex.re := by
  ext ⟨s, a⟩ ⟨t, b⟩
  rw [rt17_apply, Matrix.map_apply, rt17_VctKV]
  fin_cases s <;> fin_cases t <;> simp [rt17u, RealQT.I2, RealQT.J2]

/-- The real part of a complex positive semidefinite matrix is positive semidefinite. -/
private lemma rt17_re_posSemidef {n : Type*} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) :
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

private lemma rt17_ofReal_posSemidef {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    (hS : S.PosSemidef) : (S.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  have hsym : ∀ i j, S i j = S j i := fun i j => by
    have := congrFun (congrFun hS.1 i) j
    simpa [Matrix.conjTranspose_apply] using this.symm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym i j]
  · intro z
    have hu := hS.dotProduct_mulVec_nonneg (fun i => (z i).re)
    have hv := hS.dotProduct_mulVec_nonneg (fun i => (z i).im)
    have hre : (star z ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ z)).re =
        star (fun i => (z i).re) ⬝ᵥ (S *ᵥ fun i => (z i).re) +
        star (fun i => (z i).im) ⬝ᵥ (S *ᵥ fun i => (z i).im) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Complex.re_sum,
        Matrix.map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (star z ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ z)).im = 0 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.im_sum, Matrix.map_apply,
        Finset.mul_sum]
      have hterm : ∀ i j, (star (z i) * ((S i j : ℂ) * z j)).im =
          S i j * ((z i).re * (z j).im) - S i j * ((z i).im * (z j).re) := by
        intro i j
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      simp only [hterm, Finset.sum_sub_distrib]
      have hswap : ∑ i, ∑ j, S i j * ((z i).im * (z j).re) =
          ∑ i, ∑ j, S i j * ((z i).re * (z j).im) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hsym j i]
        ring
      rw [hswap, sub_self]
    rw [Complex.nonneg_iff]
    exact ⟨by rw [hre]; linarith, by rw [him]⟩

private lemma rt17_stdMap_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.PosSemidef) : (RealQT.stdMap A).PosSemidef := by
  rw [rt17_stdMap_eq]
  exact rt17_re_posSemidef _ (hA.conjTranspose_mul_mul_same _)

/-- `Γ(Z) ⪰ 0 ⟹ Z ⪰ 0`. -/
private lemma rt17_psd_of {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℂ)
    (h : (RealQT.stdMap Z).PosSemidef) : Z.PosSemidef := by
  have h1 := (rt17_ofReal_posSemidef _ h).mul_mul_conjTranspose_same (rt17V ι)
  rw [rt17_sq, rt17_key] at h1
  have h2 := h1.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h3 : (1 / 2 : ℝ) • ((2 : ℂ) • Z) = Z := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  rwa [h3] at h2

private lemma rt17_trace {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    (RealQT.stdMap X).trace = 2 * X.trace.re := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, rt17_apply,
    Complex.re_sum]
  simp [RealQT.I2, RealQT.J2]
  ring

private lemma rt17_Jd {ι : Type*} [DecidableEq ι] :
    Jd ι = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := rt17_J

private lemma rt17_JM {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Jd ι * RealQT.stdMap M = RealQT.stdMap (Complex.I • M) := by
  rw [rt17_Jd, ← rt17_mul, Matrix.smul_mul, Matrix.one_mul]

private lemma rt17_MJ {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    RealQT.stdMap M * Jd ι = RealQT.stdMap (Complex.I • M) := by
  rw [rt17_Jd, ← rt17_mul, Matrix.mul_smul, Matrix.mul_one]

private lemma rt17_Jcomm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Jd ι * RealQT.stdMap M = RealQT.stdMap M * Jd ι := by
  rw [rt17_JM, rt17_MJ]

private lemma rt17_JdT {ι : Type*} [Fintype ι] [DecidableEq ι] : (Jd ι)ᵀ = -Jd ι := by
  rw [rt17_Jd, ← rt17_conjTranspose, ← rt17_neg, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul]

private lemma rt17_JdJd {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι * Jd ι = -1 := by
  rw [rt17_Jd, ← rt17_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I,
    neg_one_smul, rt17_neg, rt17_one]

private lemma rt17_JdTJd {ι : Type*} [Fintype ι] [DecidableEq ι] : (Jd ι)ᵀ * Jd ι = 1 := by
  rw [rt17_JdT, neg_mul, rt17_JdJd, neg_neg]

private lemma rt17_JdJdT {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι * (Jd ι)ᵀ = 1 := by
  rw [rt17_JdT, mul_neg, rt17_JdJd, neg_neg]

private lemma rt17_conjJ {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Jd ι * RealQT.stdMap M * (Jd ι)ᵀ = RealQT.stdMap M := by
  rw [rt17_Jcomm, Matrix.mul_assoc, rt17_JdJdT, Matrix.mul_one]

private lemma rt17_conjJT {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (Jd ι)ᵀ * RealQT.stdMap M * Jd ι = RealQT.stdMap M := by
  rw [Matrix.mul_assoc, ← rt17_Jcomm, ← Matrix.mul_assoc, rt17_JdTJd, Matrix.one_mul]

/-- A real matrix commuting with `J_d` is in the image of `Γ`. -/
private lemma rt17_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (hcomm : Jd ι * Y = Y * Jd ι) :
    ∃ Z, RealQT.stdMap Z = Y := by
  have hJm : ∀ (i j : Fin 2) (a b : ι),
      (Jd ι * Y) (i, a) (j, b) = ∑ k : Fin 2, RealQT.J2 i k * Y (k, a) (j, b) := by
    intro i j a b
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Jd, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, Finset.sum_ite_eq]
  have hmJ : ∀ (i j : Fin 2) (a b : ι),
      (Y * Jd ι) (i, a) (j, b) = ∑ k : Fin 2, Y (i, a) (k, b) * RealQT.J2 k j := by
    intro i j a b
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Jd, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, Finset.sum_ite_eq']
  have e1 : ∀ a b : ι, Y (0, a) (1, b) = -Y (1, a) (0, b) := by
    intro a b
    have := congrFun (congrFun hcomm (0, a)) (0, b)
    rw [hJm, hmJ] at this
    simp [RealQT.J2] at this
    linarith
  have e2 : ∀ a b : ι, Y (1, a) (1, b) = Y (0, a) (0, b) := by
    intro a b
    have := congrFun (congrFun hcomm (0, a)) (1, b)
    rw [hJm, hmJ] at this
    simp [RealQT.J2] at this
    linarith
  let X : Matrix ι ι ℂ := fun a b => ⟨Y (0, a) (0, b), Y (1, a) (0, b)⟩
  refine ⟨X, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt17_apply]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, X, e1, e2]

/-- `½ V Γ(Z) V† = Z`. -/
private lemma rt17_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℂ) :
    (1 / 2 : ℂ) • (rt17V ι * (RealQT.stdMap Z).map (fun x => (x : ℂ)) * (rt17V ι)ᴴ) = Z := by
  rw [rt17_sq, rt17_key, smul_smul]
  norm_num

private lemma rt17_sub {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X - Y) = RealQT.stdMap X - RealQT.stdMap Y := by
  rw [sub_eq_add_neg, rt17_add, rt17_neg, ← sub_eq_add_neg]

private lemma rt17_fixedR_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (c : ℝ) (Y : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ)
    (hY : Y ∈ fixedR U) : c • Y ∈ fixedR U := by
  obtain ⟨h1, h2⟩ := hY
  refine ⟨fun g => ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, h1 g]
  · rw [Matrix.mul_smul, Matrix.smul_mul, h2]

private lemma rt17_fixedC_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (c : ℂ) (X : Matrix ι ι ℂ) (hX : X ∈ fixedC U) :
    c • X ∈ fixedC U := by
  intro g
  rw [Matrix.mul_smul, Matrix.smul_mul, hX g]

private lemma rt17_partA {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (UA : G →* Matrix.unitaryGroup ι ℂ) :
    Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StInv UA) (SR UA) := by
  obtain ⟨hbij, -⟩ := lemma_16 UA
  refine ⟨?_, ?_, ?_⟩
  · rintro ρ ⟨hρ, hfix⟩
    refine ⟨rt17_fixedR_smul UA _ _ (hbij.1 hfix), ?_, ?_, ?_⟩
    · rw [Matrix.transpose_smul, ← rt17_conjTranspose, hρ.1.1]
    · exact (rt17_stdMap_posSemidef ρ hρ.1).smul (by norm_num)
    · rw [Matrix.trace_smul, rt17_trace, hρ.2]
      norm_num
  · intro ρ1 _ ρ2 _ h
    apply rt17_injective
    have := congrArg (fun Y => (2 : ℝ) • Y) h
    simpa [smul_smul] using this
  · rintro σ ⟨hσfix, -, hσpsd, hσtr⟩
    obtain ⟨Z, hZfix, hZ⟩ := hbij.2.2 hσfix
    have hpsd : (((2 : ℝ) : ℂ) • Z).PosSemidef := by
      apply rt17_psd_of
      rw [rt17_smul, hZ]
      exact hσpsd.smul (by norm_num)
    refine ⟨((2 : ℝ) : ℂ) • Z, ⟨⟨hpsd, ?_⟩, rt17_fixedC_smul UA _ _ hZfix⟩, ?_⟩
    · have hre : (((2 : ℝ) : ℂ) • Z).trace.re = 1 := by
        have := rt17_trace (((2 : ℝ) : ℂ) • Z)
        rw [rt17_smul, hZ, Matrix.trace_smul, hσtr, smul_eq_mul] at this
        linarith
      have him : (((2 : ℝ) : ℂ) • Z).trace.im = 0 :=
        ((Complex.nonneg_iff.mp hpsd.trace_nonneg).2).symm
      exact Complex.ext (by simpa using hre) (by simpa using him)
    · show (1 / 2 : ℝ) • RealQT.stdMap (((2 : ℝ) : ℂ) • Z) = σ
      rw [rt17_smul, hZ, smul_smul]
      norm_num

private lemma rt17_partB {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (UA : G →* Matrix.unitaryGroup ι ℂ) :
    Set.BijOn RealQT.stdMap (EffInv UA) (ER UA) := by
  obtain ⟨hbij, -⟩ := lemma_16 UA
  refine ⟨?_, ?_, ?_⟩
  · rintro E ⟨⟨hE1, hE2⟩, hfix⟩
    refine ⟨hbij.1 hfix, ?_, rt17_stdMap_posSemidef E hE1, ?_⟩
    · rw [← rt17_conjTranspose, hE1.1]
    · have := rt17_stdMap_posSemidef (1 - E) hE2
      rwa [rt17_sub, rt17_one] at this
  · intro E1 _ E2 _ h
    exact rt17_injective h
  · rintro F ⟨hFfix, -, hFpsd, hF1⟩
    obtain ⟨Z, hZfix, hZ⟩ := hbij.2.2 hFfix
    refine ⟨Z, ⟨⟨rt17_psd_of Z (hZ ▸ hFpsd), rt17_psd_of (1 - Z) ?_⟩, hZfix⟩, hZ⟩
    rw [rt17_sub, rt17_one, hZ]
    exact hF1

/-- Real CP maps are `ℝ`-homogeneous. -/
private lemma rt17_cp_smul {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℝ → Matrix n n ℝ) (hΦ : RealQT.IsCP Φ) (c : ℝ) (Y : Matrix m m ℝ) :
    Φ (c • Y) = c • Φ Y := by
  obtain ⟨r, L, hL⟩ := hΦ
  rw [hL, hL, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma rt17_partE {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ F : Matrix ι ι ℂ) :
    (ρ * F).trace.re = ((1 / 2 : ℝ) • RealQT.stdMap ρ * RealQT.stdMap F).trace := by
  rw [Matrix.smul_mul, Matrix.trace_smul, ← rt17_mul, rt17_trace, smul_eq_mul]
  ring

private lemma rt17_cplx_kraus {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (L : Fin r → Matrix n m ℝ) (Y : Matrix m m ℝ) :
    (∑ k, L k * Y * (L k)ᴴ).map (fun x : ℝ => (x : ℂ)) =
      ∑ k, (L k).map (fun x : ℝ => (x : ℂ)) * Y.map (fun x : ℝ => (x : ℂ)) *
        ((L k).map (fun x : ℝ => (x : ℂ)))ᴴ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]

private lemma rt17_Itrace {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    (Complex.I • M).trace.re = -M.trace.im := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private lemma rt17_partD {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ)
    (Φt : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
    (hΦt : Φt ∈ CR UA UB) (hJ : IsJLinear Φt) :
    ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, Φ ∈ ChanInv UA UB ∧ Realifies Φt Φ := by
  obtain ⟨⟨hO, hJd⟩, ⟨r, L, hL⟩, hTP⟩ := hΦt
  have hcomm : ∀ X : Matrix ι ι ℂ,
      Jd κ * Φt (RealQT.stdMap X) = Φt (RealQT.stdMap X) * Jd κ := by
    intro X
    have h := hJd (RealQT.stdMap X)
    rw [rt17_conjJT] at h
    calc Jd κ * Φt (RealQT.stdMap X)
        = Jd κ * Φt (RealQT.stdMap X) * ((Jd κ)ᵀ * Jd κ) := by rw [rt17_JdTJd, Matrix.mul_one]
      _ = (Jd κ * Φt (RealQT.stdMap X) * (Jd κ)ᵀ) * Jd κ := by simp only [Matrix.mul_assoc]
      _ = Φt (RealQT.stdMap X) * Jd κ := by rw [h]
  set Φ : Matrix ι ι ℂ → Matrix κ κ ℂ := fun X =>
    (1 / 2 : ℂ) • (rt17V κ * (Φt (RealQT.stdMap X)).map (fun x : ℝ => (x : ℂ)) * (rt17V κ)ᴴ)
    with hΦdef
  have hreal : Realifies Φt Φ := by
    intro X
    obtain ⟨Z, hZ⟩ := rt17_range _ (hcomm X)
    rw [hΦdef]
    simp only
    rw [← hZ, rt17_inv]
  have hlin : ∀ X, Φ (Complex.I • X) = Complex.I • Φ X := by
    intro X
    apply rt17_injective
    rw [← hreal (Complex.I • X), ← rt17_JM X, hJ _ (rt17_Jcomm X), hreal X, rt17_JM]
  have heq : ∀ g X, Φ ((UA g : Matrix ι ι ℂ) * X * star (UA g : Matrix ι ι ℂ)) =
      (UB g : Matrix κ κ ℂ) * Φ X * star (UB g : Matrix κ κ ℂ) := by
    intro g X
    have hUA : (orthRep UA g)ᵀ * orthRep UA g = 1 := by
      rw [orthRep, ← rt17_conjTranspose, ← rt17_mul, ← Matrix.star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem (UA g).prop, rt17_one]
    have h1 : RealQT.stdMap ((UA g : Matrix ι ι ℂ) * X * star (UA g : Matrix ι ι ℂ)) =
        orthRep UA g * RealQT.stdMap X * (orthRep UA g)ᵀ := by
      rw [orthRep, rt17_mul, rt17_mul, Matrix.star_eq_conjTranspose, rt17_conjTranspose]
    have h2 : RealQT.stdMap ((UB g : Matrix κ κ ℂ) * Φ X * star (UB g : Matrix κ κ ℂ)) =
        orthRep UB g * RealQT.stdMap (Φ X) * (orthRep UB g)ᵀ := by
      rw [orthRep, rt17_mul, rt17_mul, Matrix.star_eq_conjTranspose, rt17_conjTranspose]
    have h3 := hO g (orthRep UA g * RealQT.stdMap X * (orthRep UA g)ᵀ)
    have h4 : (orthRep UA g)ᵀ * (orthRep UA g * RealQT.stdMap X * (orthRep UA g)ᵀ) *
        orthRep UA g = RealQT.stdMap X := by
      simp only [← Matrix.mul_assoc]
      rw [hUA, Matrix.one_mul, Matrix.mul_assoc, hUA, Matrix.mul_one]
    rw [h4] at h3
    apply rt17_injective
    rw [← hreal, h1, ← h3, hreal, h2]
  have hre : ∀ X, (Φ X).trace.re = X.trace.re := by
    intro X
    have h := hTP (RealQT.stdMap X)
    rw [hreal, rt17_trace, rt17_trace] at h
    linarith
  have hTPc : RealQT.IsTP Φ := by
    intro X
    apply Complex.ext (hre X)
    have := hre (Complex.I • X)
    rw [hlin X, rt17_Itrace (Φ X), rt17_Itrace X] at this
    linarith
  have hCP : RealQT.IsCP Φ := by
    refine ⟨r, fun k => (1 / 2 : ℂ) • (rt17V κ * (L k).map (fun x : ℝ => (x : ℂ)) *
      (rt17V ι)ᴴ), fun X => ?_⟩
    have hA : (Φt (RealQT.stdMap X)).map (fun x : ℝ => (x : ℂ)) -
        Complex.I • (Φt (RealQT.stdMap (Complex.I • X))).map (fun x : ℝ => (x : ℂ)) =
        ∑ k, (L k).map (fun x : ℝ => (x : ℂ)) * ((rt17V ι)ᴴ * X * rt17V ι) *
          ((L k).map (fun x : ℝ => (x : ℂ)))ᴴ := by
      rw [hL, hL, rt17_cplx_kraus, rt17_cplx_kraus, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← rt17_key2, ← rt17_sq, ← rt17_sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    have h2 : Φ X = (1 / 2 : ℂ) • (Φ X - Complex.I • Φ (Complex.I • X)) := by
      rw [hlin, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ,
        smul_smul]
      norm_num
    have h3 : Φ X - Complex.I • Φ (Complex.I • X) = (1 / 2 : ℂ) • (rt17V κ *
        ((Φt (RealQT.stdMap X)).map (fun x : ℝ => (x : ℂ)) -
          Complex.I • (Φt (RealQT.stdMap (Complex.I • X))).map (fun x : ℝ => (x : ℂ))) *
        (rt17V κ)ᴴ) := by
      rw [hΦdef]
      simp only
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        smul_comm Complex.I (1 / 2 : ℂ)]
    rw [h2, h3, hA, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hs]
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine ⟨Φ, ⟨⟨⟨hCP, hTPc⟩, heq⟩, hreal⟩, fun Φ' hΦ' => ?_⟩
  funext X
  apply rt17_injective
  rw [← hΦ'.2 X, ← hreal X]

private lemma rt17_sum_stdMap {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : α → Matrix ι ι ℂ) : ∑ a, RealQT.stdMap (E a) = RealQT.stdMap (∑ a, E a) := by
  let Γ : Matrix ι ι ℂ →+ Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
    { toFun := RealQT.stdMap
      map_zero' := by ext ⟨i, a⟩ ⟨j, b⟩; simp [rt17_apply]
      map_add' := rt17_add }
  exact (map_sum Γ E Finset.univ).symm

private lemma rt17_inv_val {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup n ℂ) (g : G) :
    ((U g⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = star (U g : Matrix n n ℂ) := by
  rw [map_inv]
  rfl

private lemma rt17_partC {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ)
    (hΦ : Φ ∈ ChanInv UA UB) : ∃ Φt ∈ CR UA UB, Realifies Φt Φ := by
  obtain ⟨⟨⟨r, K, hK⟩, hTP⟩, heq⟩ := hΦ
  set T : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
    fun Y => (1 / 2 : ℝ) • (Y + Jd ι * Y * (Jd ι)ᵀ) with hTdef
  set Φt : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ :=
    fun Y => ∑ k, rt17Γ (K k) * T Y * (rt17Γ (K k))ᵀ with hΦtdef
  have hTcomm : ∀ Y, Jd ι * T Y = T Y * Jd ι := by
    intro Y
    have e1 : Jd ι * (Jd ι * Y * (Jd ι)ᵀ) = Y * Jd ι := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rt17_JdJd, rt17_JdT]
      simp
    have e2 : Jd ι * Y * (Jd ι)ᵀ * Jd ι = Jd ι * Y := by
      rw [Matrix.mul_assoc (Jd ι * Y), rt17_JdTJd, Matrix.mul_one]
    rw [hTdef]
    simp only
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, e1, e2, add_comm]
  have hTΓ : ∀ X, T (RealQT.stdMap X) = RealQT.stdMap X := by
    intro X
    rw [hTdef]
    simp only
    rw [rt17_conjJ, ← two_smul ℝ, smul_smul]
    norm_num
  have hΦt_of : ∀ Y W, T Y = RealQT.stdMap W → Φt Y = RealQT.stdMap (Φ W) := by
    intro Y W hW
    rw [hΦtdef]
    simp only
    rw [hW, hK W, ← rt17_sum_stdMap]
    exact Finset.sum_congr rfl (fun k _ => rt17_kraus (K k) W)
  have hrep : ∀ Y, ∃ W, T Y = RealQT.stdMap W := fun Y =>
    (rt17_range (T Y) (hTcomm Y)).imp (fun W h => h.symm)
  have hreal : Realifies Φt Φ := fun X => hΦt_of _ X (hTΓ X)
  refine ⟨Φt, ⟨⟨?_, ?_⟩, ?_, ?_⟩, hreal⟩
  · intro g X
    obtain ⟨W, hW⟩ := hrep X
    have hOAJ : Jd ι * (orthRep UA g)ᵀ = (orthRep UA g)ᵀ * Jd ι := by
      rw [orthRep, ← rt17_conjTranspose, rt17_Jcomm]
    have hOAJt : orthRep UA g * (Jd ι)ᵀ = (Jd ι)ᵀ * orthRep UA g := by
      rw [rt17_JdT, Matrix.mul_neg, Matrix.neg_mul, orthRep, rt17_Jcomm]
    have hT' : T ((orthRep UA g)ᵀ * X * orthRep UA g) =
        (orthRep UA g)ᵀ * T X * orthRep UA g := by
      rw [hTdef]
      simp only
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      congr 2
      calc Jd ι * ((orthRep UA g)ᵀ * X * orthRep UA g) * (Jd ι)ᵀ
          = (Jd ι * (orthRep UA g)ᵀ) * X * (orthRep UA g * (Jd ι)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = ((orthRep UA g)ᵀ * Jd ι) * X * ((Jd ι)ᵀ * orthRep UA g) := by rw [hOAJ, hOAJt]
        _ = (orthRep UA g)ᵀ * (Jd ι * X * (Jd ι)ᵀ) * orthRep UA g := by
            simp only [Matrix.mul_assoc]
    have hW' : T ((orthRep UA g)ᵀ * X * orthRep UA g) =
        RealQT.stdMap (star (UA g : Matrix ι ι ℂ) * W * (UA g : Matrix ι ι ℂ)) := by
      rw [hT', hW, orthRep, rt17_mul, rt17_mul, Matrix.star_eq_conjTranspose, rt17_conjTranspose]
    rw [hΦt_of _ _ hW', hΦt_of _ _ hW]
    have hinv := heq g⁻¹ W
    rw [rt17_inv_val UA, rt17_inv_val UB, star_star, star_star] at hinv
    rw [hinv, orthRep, ← rt17_conjTranspose, ← rt17_mul, ← rt17_mul,
      ← Matrix.star_eq_conjTranspose]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Unitary.mul_star_self_of_mem (UB g).prop, Matrix.one_mul, Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem (UB g).prop, Matrix.mul_one]
  · intro X
    have hT2 : T ((Jd ι)ᵀ * X * Jd ι) = T X := by
      have e1 : Jd ι * ((Jd ι)ᵀ * X * Jd ι) * (Jd ι)ᵀ = X := by
        simp only [← Matrix.mul_assoc]
        rw [rt17_JdJdT, Matrix.one_mul, Matrix.mul_assoc, rt17_JdJdT, Matrix.mul_one]
      have e2 : (Jd ι)ᵀ * X * Jd ι = Jd ι * X * (Jd ι)ᵀ := by
        rw [rt17_JdT]
        simp [Matrix.neg_mul, Matrix.mul_neg]
      rw [hTdef]
      simp only
      rw [e1, e2, add_comm]
    obtain ⟨W, hW⟩ := hrep X
    have hW2 : T ((Jd ι)ᵀ * X * Jd ι) = RealQT.stdMap W := by rw [hT2, hW]
    rw [hΦt_of _ _ hW2, hΦt_of _ _ hW, rt17_conjJ]
  · refine ⟨r + r, Fin.append (fun k => Real.sqrt (1 / 2) • rt17Γ (K k))
      (fun k => Real.sqrt (1 / 2) • (rt17Γ (K k) * Jd ι)), fun Y => ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hΦtdef]
    simp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hc : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    rw [hTdef]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, Matrix.mul_add,
      Matrix.add_mul, smul_add, Matrix.mul_assoc]
  · intro Y
    obtain ⟨W, hW⟩ := hrep Y
    rw [hΦt_of _ _ hW, rt17_trace, hTP W, ← rt17_trace, ← hW, hTdef]
    simp only
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm (Jd ι * Y),
      ← Matrix.mul_assoc, rt17_JdTJd, Matrix.one_mul, smul_eq_mul]
    ring

/-- **Theorem 17** (the embedded real quantum theory of the symmetry, arXiv:2610.06767v1, pp. 28–29;
channel clause corrected). Let `U_A`, `U_B` be unitary representations of a group `G`.
(a) `ρ ↦ ½Γ(ρ)` is a bijection from `St_{QT^inv_G}(A)` onto `S^{G,J}_ℝ(A)` (Eqs. (131), (134a));
(b) `F ↦ Γ(F)` is a bijection from `Eff_{QT^inv_G}(A)` onto `E^{G,J}_ℝ(A)` (Eqs. (132), (134b));
(c1) every `Φ ∈ Chan_{QT^inv_G}(A → B)` has a realification `Φ̃ ∈ C^{G,J}_ℝ(A → B)`,
`Φ̃ ∘ Γ = Γ ∘ Φ` (Eqs. (133), (134c));
(c2) every `J`-linear `Φ̃ ∈ C^{G,J}_ℝ(A → B)` realifies exactly one `Φ ∈ Chan_{QT^inv_G}(A → B)`;
(d) Born pairings are preserved: `Re Tr[ρ F] = Tr[½Γ(ρ) Γ(F)]` and
`Re Tr[E Φ(ρ)] = Tr[Γ(E) Φ̃(½Γ(ρ))]` whenever `Φ̃` realifies `Φ` (Eq. (135)). -/
theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) :
    Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StInv UA) (SR UA) ∧
      Set.BijOn RealQT.stdMap (EffInv UA) (ER UA) ∧
      (∀ Φ ∈ ChanInv UA UB, ∃ Φt ∈ CR UA UB, Realifies Φt Φ) ∧
      (∀ Φt ∈ CR UA UB, IsJLinear Φt →
        ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, Φ ∈ ChanInv UA UB ∧ Realifies Φt Φ) ∧
      (∀ ρ ∈ StInv UA, ∀ F ∈ EffInv UA,
        (ρ * F).trace.re = ((1 / 2 : ℝ) • RealQT.stdMap ρ * RealQT.stdMap F).trace) ∧
      ∀ ρ ∈ StInv UA, ∀ E ∈ EffInv UB, ∀ Φ ∈ ChanInv UA UB, ∀ Φt ∈ CR UA UB,
        Realifies Φt Φ →
          (E * Φ ρ).trace.re = (RealQT.stdMap E * Φt ((1 / 2 : ℝ) • RealQT.stdMap ρ)).trace := by
  refine ⟨rt17_partA UA, rt17_partB UA, fun Φ hΦ => rt17_partC UA UB Φ hΦ, fun Φt hΦt hJ => rt17_partD UA UB Φt hΦt hJ, fun ρ _ F _ => rt17_partE ρ F, ?_⟩
  intro ρ _ E _ Φ _ Φt hΦt hreal
  rw [rt17_cp_smul Φt hΦt.2.1, hreal, Matrix.mul_smul, Matrix.trace_smul, ← rt17_mul, rt17_trace,
    smul_eq_mul]
  ring
