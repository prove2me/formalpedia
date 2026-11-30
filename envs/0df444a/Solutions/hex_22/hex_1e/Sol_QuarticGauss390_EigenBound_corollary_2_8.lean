-- Prove2me | solution 1 for QuarticGauss390.EigenBound.corollary_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:48.380176+00:00
-- url     : https://prove2.me/submissions/0632a30a-fec5-40ce-94ac-d54eaf1ad4f2

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments

open Matrix

namespace QG390C28
open QuarticGauss390.EigenBound

variable {n : ℕ}

noncomputable def cv (C : CAR n) (v : Fin (2 * n) → ℂ) : Op n := ∑ k, v k • C.c k

lemma cv_add (C : CAR n) (v w : Fin (2 * n) → ℂ) : cv C (v + w) = cv C v + cv C w := by
  simp [cv, add_smul, Finset.sum_add_distrib]

lemma cv_smul (C : CAR n) (a : ℂ) (v : Fin (2 * n) → ℂ) : cv C (a • v) = a • cv C v := by
  simp [cv, Finset.smul_sum, smul_smul]

lemma cv_zero (C : CAR n) : cv C 0 = 0 := by simp [cv]

lemma anti' (C : CAR n) (a b : Fin (2 * n)) :
    C.c a * C.c b = (if a = b then (2 : ℂ) • (1 : Op n) else 0) - C.c b * C.c a := by
  rw [← C.anticomm a b]; abel

lemma comm3 (C : CAR n) (a b k : Fin (2 * n)) :
    C.c a * C.c b * C.c k - C.c k * (C.c a * C.c b) =
      (if b = k then (2 : ℂ) else 0) • C.c a - (if a = k then (2 : ℂ) else 0) • C.c b := by
  have h1 : C.c a * C.c b * C.c k = C.c a * (C.c b * C.c k) := mul_assoc _ _ _
  rw [h1, anti' C b k, mul_sub, ← mul_assoc, anti' C a k, sub_mul]
  split_ifs <;> simp [mul_assoc] <;> abel

/-- the generator of the adjoint action of `Q_x` on Majoranas -/
noncomputable def Lgen (x : Pair n → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun a k => ∑ p : Pair n, (x p : ℂ) * Complex.I *
    ((if p.1.2 = k ∧ p.1.1 = a then (2 : ℂ) else 0) - (if p.1.1 = k ∧ p.1.2 = a then (2 : ℂ) else 0))

lemma Lgen_transpose (x : Pair n → ℝ) : (Lgen x)ᵀ = -Lgen x := by
  ext a k
  show Lgen x k a = -(Lgen x a k)
  unfold Lgen
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [and_comm]
  ring

lemma comm_ck (C : CAR n) (x : Pair n → ℝ) (k : Fin (2 * n)) :
    quadHam C x * C.c k - C.c k * quadHam C x = ∑ a, Lgen x a k • C.c a := by
  simp only [quadHam, qOp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Lgen, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← smul_sub, ← smul_sub,
    comm3]
  simp only [mul_smul, ← Finset.smul_sum]
  congr 2
  by_cases hA : p.1.2 = k <;> by_cases hB : p.1.1 = k <;>
    simp [hA, hB, sub_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma comm_cv (C : CAR n) (x : Pair n → ℝ) (v : Fin (2 * n) → ℂ) :
    quadHam C x * cv C v - cv C v * quadHam C x = cv C (Lgen x *ᵥ v) := by
  simp only [cv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, comm_ck, mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  ring_nf


lemma deriv_part (C : CAR n) (A : Op n) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (h : ∀ v, A * cv C v - cv C v * A = cv C (M *ᵥ v)) (w : Fin (2 * n) → ℂ)
    (X Y : Op n) (E : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    (X * -A * cv C (E *ᵥ w) + X * cv C ((M * E) *ᵥ w)) * Y + X * cv C (E *ᵥ w) * (A * Y) = 0 := by
  rw [← mulVec_mulVec, ← h]
  noncomm_ring

set_option backward.isDefEq.respectTransparency false in
lemma exp_conj_cv (C : CAR n) (A : Op n) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (h : ∀ v, A * cv C v - cv C v * A = cv C (M *ᵥ v)) (w : Fin (2 * n) → ℂ) :
    NormedSpace.exp A * cv C w = cv C (NormedSpace.exp M *ᵥ w) * NormedSpace.exp A := by
  open scoped Matrix.Norms.Operator in
  have key : NormedSpace.exp (-A) * cv C (NormedSpace.exp M *ᵥ w) * NormedSpace.exp A = cv C w := by
    let Φl : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ →ₗ[ℂ] Op n :=
      { toFun := fun N => cv C (N *ᵥ w)
        map_add' := by intro N N'; simp [add_mulVec, cv_add]
        map_smul' := by intro c N; simp [smul_mulVec, cv_smul] }
    let Φ := LinearMap.toContinuousLinearMap Φl
    have hΦ : ∀ N, Φ N = cv C (N *ᵥ w) := fun N => rfl
    let F : ℂ → Op n := fun t =>
      NormedSpace.exp (t • -A) * Φ (NormedSpace.exp (t • M)) * NormedSpace.exp (t • A)
    have hF : ∀ t, HasDerivAt F 0 t := by
      intro t
      have h1 := hasDerivAt_exp_smul_const (-A) t
      have h2 := Φ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' M t)
      have h3 := hasDerivAt_exp_smul_const' A t
      have := (h1.fun_mul h2).fun_mul h3
      simp only [Function.comp_apply, hΦ] at this
      rw [deriv_part C A M h w] at this
      exact this
    have hc := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
      (fun t => (hF t).deriv) 1 0
    simp only [F, one_smul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, hΦ,
      one_mulVec] at hc
    exact hc
  have hinv : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel,
      NormedSpace.exp_zero]
  calc NormedSpace.exp A * cv C w
      = NormedSpace.exp A * (NormedSpace.exp (-A) * cv C (NormedSpace.exp M *ᵥ w) *
          NormedSpace.exp A) := by rw [key]
    _ = (NormedSpace.exp A * NormedSpace.exp (-A)) * cv C (NormedSpace.exp M *ᵥ w) *
          NormedSpace.exp A := by noncomm_ring
    _ = _ := by rw [hinv, one_mul]

end QG390C28

open Matrix

namespace QG390C28
open QuarticGauss390.EigenBound InnerProductSpace

variable {n : ℕ}

def half (a : Fin (2 * n)) : Fin n := ⟨a.val / 2, by omega⟩

lemma half_even (j : Fin n) : half (evenIdx j) = j := Fin.ext (by simp [half, evenIdx])
lemma half_odd (j : Fin n) : half (oddIdx j) = j := Fin.ext (by simp [half, oddIdx]; omega)

noncomputable def sel (w : Fin n → Fin (2 * n) → ℂ) (a i : Fin (2 * n)) : ℝ :=
  if a.val % 2 = 0 then (w (half a) i).re else (w (half a) i).im

lemma rotAnn_eq (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (j : Fin n) :
    rotAnnihilation C O j =
      cv C (fun i => (1 / 2 : ℂ) * ((O (evenIdx j) i : ℂ) + Complex.I * (O (oddIdx j) i : ℂ))) := by
  simp only [rotAnnihilation, rotMajorana, cv, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul, ← add_smul, ← mul_add]

lemma real_orth (w : Fin n → Fin (2 * n) → ℂ)
    (horth : ∀ j l, (∑ i, w l i * star (w j i)) = if j = l then 1 else 0)
    (hiso : ∀ j l, w j ⬝ᵥ w l = 0) (j l : Fin n) :
    (∑ i, (w j i).re * (w l i).re = if j = l then 1 / 2 else 0) ∧
    (∑ i, (w j i).im * (w l i).im = if j = l then 1 / 2 else 0) ∧
    (∑ i, (w j i).re * (w l i).im = 0) := by
  have hre : (if j = l then (1:ℂ) else 0).re = if j = l then 1 else 0 := by split_ifs <;> simp
  have him : (if j = l then (1:ℂ) else 0).im = 0 := by split_ifs <;> simp
  have h1 := congrArg Complex.re (horth j l)
  have h2 := congrArg Complex.im (horth j l)
  rw [hre] at h1; rw [him] at h2
  have h3 := congrArg Complex.re (hiso j l)
  have h4 := congrArg Complex.im (hiso j l)
  simp only [dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im] at h1 h2 h3 h4
  have e1 : ∑ i, ((w l i).re * (w j i).re - (w l i).im * -(w j i).im) =
      ∑ i, (w j i).re * (w l i).re + ∑ i, (w j i).im * (w l i).im := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ((w l i).re * -(w j i).im + (w l i).im * (w j i).re) =
      ∑ i, (w j i).re * (w l i).im - ∑ i, (w l i).re * (w j i).im := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, ((w j i).re * (w l i).re - (w j i).im * (w l i).im) =
      ∑ i, (w j i).re * (w l i).re - ∑ i, (w j i).im * (w l i).im := by
    rw [← Finset.sum_sub_distrib]
  have e4 : ∑ i, ((w j i).re * (w l i).im + (w j i).im * (w l i).re) =
      ∑ i, (w j i).re * (w l i).im + ∑ i, (w l i).re * (w j i).im := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte] at h1 h2 ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [hjl, ↓reduceIte] at h1 h2 ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

noncomputable def Ogen (w : Fin n → Fin (2 * n) → ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a i => Real.sqrt 2 * sel w a i

lemma orth_of_unit (w : Fin n → Fin (2 * n) → ℂ)
    (horth : ∀ j l, (∑ i, w l i * star (w j i)) = if j = l then 1 else 0)
    (hiso : ∀ j l, w j ⬝ᵥ w l = 0) :
    Ogen w ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext a b
  simp only [Ogen, mul_apply, transpose_apply, one_apply, of_apply]
  have hs : ∀ i, Real.sqrt 2 * sel w a i * (Real.sqrt 2 * sel w b i) = 2 * (sel w a i * sel w b i) := by
    intro i
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    linear_combination (sel w a i * sel w b i) * this
  simp only [hs, ← Finset.mul_sum]
  have hab : a = b ↔ (half a = half b ∧ a.val % 2 = b.val % 2) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      apply Fin.ext
      have := congrArg Fin.val h1
      simp [half] at this
      omega
  obtain ⟨r1, r2, r3⟩ := real_orth w horth hiso (half a) (half b)
  obtain ⟨-, -, r4⟩ := real_orth w horth hiso (half b) (half a)
  simp only [sel]
  rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb <;>
    simp only [ha, hb, if_true, if_false, one_ne_zero, zero_ne_one, true_and, and_false, and_true,
      hab, r1, r2] <;> try (split_ifs <;> norm_num)
  · rw [r3]; simp
  · rw [show ∑ i, (w (half a) i).im * (w (half b) i).re = ∑ i, (w (half b) i).re * (w (half a) i).im
      from Finset.sum_congr rfl fun i _ => mul_comm _ _, r4]; simp


lemma rot_of_unit (C : CAR n) (w : Fin n → Fin (2 * n) → ℂ) (ψ : Vec n)
    (hann : ∀ j, cv C (w j) *ᵥ ψ = 0) (j : Fin n) :
    rotAnnihilation C (Ogen w) j *ᵥ ψ = 0 := by
  rw [rotAnn_eq]
  have he : (evenIdx j).val % 2 = 0 := by simp [evenIdx]
  have ho : (oddIdx j).val % 2 = 1 := by simp [oddIdx]
  have : (fun i => (1 / 2 : ℂ) * (((Ogen w) (evenIdx j) i : ℂ) +
      Complex.I * ((Ogen w) (oddIdx j) i : ℂ))) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • w j := by
    ext i
    simp only [Ogen, of_apply, sel, he, ho, half_even, half_odd, ↓reduceIte, one_ne_zero,
      Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im (w j i)]
    push_cast
    try ring
  rw [this, cv_smul, smul_mulVec, hann, smul_zero]

lemma cone_of_rot (C : CAR n) (ψ : Vec n) (hψ : ψ ≠ 0)
    (h : ∃ O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ, ∀ j, rotAnnihilation C O j *ᵥ ψ = 0) :
    InGaussianCone C ψ := by
  obtain ⟨O, hO, hann⟩ := h
  set N : ℝ := ∑ i, ‖ψ i‖ ^ 2 with hNdef
  have hN : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun k => ‖ψ k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i))
  have hdot : star ψ ⬝ᵥ ψ = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hNdef]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  set r : ℝ := (Real.sqrt N)⁻¹ with hr
  have hrr : r * (r * N) = 1 := by
    rw [hr, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  refine Or.inr ⟨(Real.sqrt N : ℂ), (r : ℂ) • ψ, ⟨?_, O, hO, fun j => ?_⟩, ?_⟩
  · unfold IsState
    rw [star_smul, smul_dotProduct, dotProduct_smul, hdot]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hrr
  · rw [mulVec_smul, hann j, smul_zero]
  · rw [smul_smul, ← Complex.ofReal_mul, hr, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hN),
      Complex.ofReal_one, one_smul]

lemma cone_of_iso (C : CAR n) (u : Fin n → Fin (2 * n) → ℂ) (hli : LinearIndependent ℂ u)
    (hiso : ∀ j l, u j ⬝ᵥ u l = 0) (ψ : Vec n) (hann : ∀ j, cv C (u j) *ᵥ ψ = 0) :
    InGaussianCone C ψ := by
  by_cases hψ : ψ = 0
  · exact Or.inl hψ
  apply cone_of_rot C ψ hψ
  let f : Fin n → EuclideanSpace ℂ (Fin (2 * n)) := fun j => WithLp.toLp 2 (u j)
  have hf : LinearIndependent ℂ f :=
    hli.map' (WithLp.linearEquiv 2 ℂ (Fin (2 * n) → ℂ)).symm.toLinearMap (LinearEquiv.ker _)
  let e := gramSchmidtNormed ℂ f
  have he : Orthonormal ℂ e := gramSchmidtNormed_orthonormal hf
  have hspan : ∀ j, e j ∈ Submodule.span ℂ (Set.range f) := by
    intro j
    rw [← span_gramSchmidt ℂ f, ← span_gramSchmidtNormed_range]
    exact Submodule.subset_span ⟨j, rfl⟩
  have P1 : ∀ x ∈ Submodule.span ℂ (Set.range f),
      (∀ l, WithLp.ofLp x ⬝ᵥ u l = 0) ∧ cv C (WithLp.ofLp x) *ᵥ ψ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨fun l => hiso j l, hann j⟩
    | zero => simp [cv_zero]
    | add y z _ _ hy hz =>
      refine ⟨fun l => ?_, ?_⟩
      · simp [add_dotProduct, hy.1 l, hz.1 l]
      · simp [cv_add, add_mulVec, hy.2, hz.2]
    | smul a y _ hy =>
      refine ⟨fun l => ?_, ?_⟩
      · simp [smul_dotProduct, hy.1 l]
      · simp [cv_smul, smul_mulVec, hy.2]
  have P2 : ∀ x ∈ Submodule.span ℂ (Set.range f), ∀ y ∈ Submodule.span ℂ (Set.range f),
      WithLp.ofLp x ⬝ᵥ WithLp.ofLp y = 0 := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [dotProduct_comm]
      exact (P1 y hy).1 j
    | zero => simp
    | add z z' _ _ h1 h2 => simp [add_dotProduct, h1, h2]
    | smul a z _ h1 => simp [smul_dotProduct, h1]
  let w : Fin n → Fin (2 * n) → ℂ := fun j => WithLp.ofLp (e j)
  refine ⟨Ogen w, orth_of_unit w ?_ ?_, rot_of_unit C w ψ ?_⟩
  · intro j l
    have := orthonormal_iff_ite.mp he j l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct, w] using this
  · intro j l
    exact P2 _ (hspan j) _ (hspan l)
  · intro j
    exact (P1 _ (hspan j)).2

end QG390C28

open Matrix

namespace QG390C28
open QuarticGauss390.EigenBound InnerProductSpace

variable {n : ℕ}

lemma even_inj (j l : Fin n) : evenIdx j = evenIdx l ↔ j = l := by
  simp [evenIdx, Fin.ext_iff]
lemma odd_inj (j l : Fin n) : oddIdx j = oddIdx l ↔ j = l := by
  simp [oddIdx, Fin.ext_iff]
lemma even_ne_odd (j l : Fin n) : evenIdx j ≠ oddIdx l := by
  simp only [evenIdx, oddIdx, ne_eq, Fin.ext_iff]; omega
lemma odd_ne_even (j l : Fin n) : oddIdx j ≠ evenIdx l := fun h => even_ne_odd l j h.symm

noncomputable def wO (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (j : Fin n) : Fin (2 * n) → ℂ :=
  fun i => (1 / 2 : ℂ) * ((O (evenIdx j) i : ℂ) + Complex.I * (O (oddIdx j) i : ℂ))

lemma O_ent {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (a b : Fin (2 * n)) :
    ∑ i, O a i * O b i = if a = b then 1 else 0 := by
  rw [Matrix.mem_orthogonalGroup_iff] at hO
  have := congrFun (congrFun hO a) b
  simpa [mul_apply, one_apply] using this

lemma wO_iso {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (j l : Fin n) : wO O j ⬝ᵥ wO O l = 0 := by
  have : wO O j ⬝ᵥ wO O l = (1 / 4 : ℂ) * (((∑ i, O (evenIdx j) i * O (evenIdx l) i) -
      ∑ i, O (oddIdx j) i * O (oddIdx l) i : ℝ) : ℂ) + (Complex.I / 4) *
      (((∑ i, O (evenIdx j) i * O (oddIdx l) i) + ∑ i, O (oddIdx j) i * O (evenIdx l) i : ℝ) : ℂ) := by
    simp only [dotProduct, wO]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination ((O (oddIdx j) i : ℂ) * (O (oddIdx l) i : ℂ) / 4) * Complex.I_sq
  rw [this, O_ent hO, O_ent hO, O_ent hO, O_ent hO]
  simp [even_inj, odd_inj, even_ne_odd, odd_ne_even]

lemma wO_herm {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (j l : Fin n) :
    ∑ i, wO O l i * star (wO O j i) = if j = l then 1 / 2 else 0 := by
  have : ∑ i, wO O l i * star (wO O j i) = (1 / 4 : ℂ) * (((∑ i, O (evenIdx l) i * O (evenIdx j) i) +
      ∑ i, O (oddIdx l) i * O (oddIdx j) i : ℝ) : ℂ) + (Complex.I / 4) *
      (((∑ i, O (oddIdx l) i * O (evenIdx j) i) - ∑ i, O (evenIdx l) i * O (oddIdx j) i : ℝ) : ℂ) := by
    simp only [wO, star_mul', star_add, star_div₀, star_one, Complex.star_def,
      Complex.conj_ofReal, map_mul, Complex.conj_I, map_ofNat]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(O (oddIdx l) i : ℂ) * (O (oddIdx j) i : ℂ) / 4) * Complex.I_sq
  rw [this, O_ent hO, O_ent hO, O_ent hO, O_ent hO]
  by_cases h : j = l
  · subst h; simp [even_ne_odd, odd_ne_even]; norm_num
  · have h' : l ≠ j := Ne.symm h
    simp [even_inj, odd_inj, even_ne_odd, odd_ne_even, h, h']

lemma wO_li {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) : LinearIndependent ℂ (wO O) := by
  let v : Fin n → EuclideanSpace ℂ (Fin (2 * n)) := fun j => WithLp.toLp 2 (wO O j)
  have hinner : ∀ j l, inner ℂ (v j) (v l) = if j = l then 1 / 2 else 0 := by
    intro j l
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← wO_herm hO j l]
    rfl
  have hv : LinearIndependent ℂ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun j hj => ?_) (fun j l hjl => ?_)
    · have := hinner j j
      rw [hj, inner_zero_left] at this
      simp at this
    · show inner ℂ (v j) (v l) = 0
      rw [hinner j l, if_neg hjl]
  exact hv.map' (WithLp.linearEquiv 2 ℂ (Fin (2 * n) → ℂ)).toLinearMap (LinearEquiv.ker _)

end QG390C28

open QuarticGauss390.EigenBound QG390C28 in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (x : Pair n → ℝ) (z : ℂ)
    (v : Vec n) (hv : InGaussianCone C v) :
    InGaussianCone C (NormedSpace.exp (z • quadHam C x) *ᵥ v) := by
  rcases hv with rfl | ⟨α, g, ⟨hg1, O, hO, hgO⟩, rfl⟩
  · left; exact mulVec_zero _
  set A : Op n := z • quadHam C x with hA
  set M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := z • Lgen x with hM
  have hcomm : ∀ w, A * cv C w - cv C w * A = cv C (M *ᵥ w) := by
    intro w
    rw [hA, hM, smul_mul_assoc, mul_smul_comm, ← smul_sub, comm_cv, smul_mulVec, cv_smul]
  set E := NormedSpace.exp M with hE
  have hEinv : NormedSpace.exp (-M) * E = 1 := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl M)), neg_add_cancel,
      NormedSpace.exp_zero]
  have hET : Eᵀ = NormedSpace.exp (-M) := by
    rw [hE, ← Matrix.exp_transpose, hM, transpose_smul, Lgen_transpose, smul_neg]
  -- the transformed isotropic family
  let u : Fin n → Fin (2 * n) → ℂ := fun j => E *ᵥ wO O j
  have hinj : Function.Injective (Matrix.mulVecLin E) := by
    intro a b hab
    have : NormedSpace.exp (-M) *ᵥ (E *ᵥ a) = NormedSpace.exp (-M) *ᵥ (E *ᵥ b) := by
      simp only [Matrix.mulVecLin_apply] at hab; rw [hab]
    simpa [mulVec_mulVec, hEinv] using this
  have hli : LinearIndependent ℂ u :=
    (wO_li hO).map' (Matrix.mulVecLin E) (LinearMap.ker_eq_bot.mpr hinj)
  have hiso : ∀ j l, u j ⬝ᵥ u l = 0 := by
    intro j l
    simp only [u]
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, hET, hEinv, one_mulVec]
    exact wO_iso hO j l
  have hann : ∀ j, cv C (u j) *ᵥ (NormedSpace.exp A *ᵥ g) = 0 := by
    intro j
    have hr : cv C (wO O j) = rotAnnihilation C O j := (rotAnn_eq C O j).symm
    rw [mulVec_mulVec, ← exp_conj_cv C A M hcomm, ← mulVec_mulVec, hr, hgO j, mulVec_zero]
  have hψ := cone_of_iso C u hli hiso _ hann
  rcases hψ with h0 | ⟨β, g', hg', hψ⟩
  · left; rw [mulVec_smul, h0, smul_zero]
  · right; exact ⟨α * β, g', hg', by rw [mulVec_smul, hψ, smul_smul]⟩
