-- Prove2me | solution 1 for SublinearPauli.Fidelity.depolarized_purity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:12:58.764136+00:00
-- url     : https://prove2.me/submissions/c03f5f77-1121-4163-876d-04cb89b249fc

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear SublinearPauli.Fidelity
open scoped ComplexOrder Matrix

lemma dpAux_letter_sum {M : Type*} [AddCommMonoid M] (f : Letter → M) :
    ∑ L, f L = f Letter.I + f Letter.X + f Letter.Y + f Letter.Z := by
  show ∑ L ∈ ({Letter.I, Letter.X, Letter.Y, Letter.Z} : Finset Letter), f L = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc, add_assoc]

noncomputable def dpKr (t : ℝ) (b a e c : Fin 2) : ℝ :=
  (1 - t) * (if b = a ∧ e = c then 1 else 0) + 2 * t * (if b = e ∧ a = c then 1 else 0)

lemma dpAux_letter_id (t : ℝ) (b a e c : Fin 2) :
    ∑ L : Letter, (if L = Letter.I then (1 : ℂ) else (t : ℂ)) *
        DirectFidelity.State.pauli1 L.index b a *
        (starRingEnd ℂ) (DirectFidelity.State.pauli1 L.index e c) = (dpKr t b a e c : ℂ) := by
  rw [dpAux_letter_sum]
  fin_cases b <;> fin_cases a <;> fin_cases e <;> fin_cases c <;>
    simp [dpKr, Letter.index, DirectFidelity.State.pauli1] <;> ring_nf <;> simp [Complex.ext_iff] <;> ring

lemma dpAux_pair_prod {ι α R : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [CommSemiring R]
    (h : ι → α → α → R) :
    ∑ u : ι → α, ∑ v : ι → α, ∏ i, h i (u i) (v i) = ∏ i, ∑ a, ∑ b, h i a b := by
  have h1 : ∀ i, ∑ a, ∑ b, h i a b = ∑ p : α × α, h i p.1 p.2 := fun i =>
    (Fintype.sum_prod_type' (fun a b => h i a b)).symm
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  rw [← Fintype.sum_prod_type' (fun (u v : ι → α) => ∏ i, h i (u i) (v i))]
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)).symm _ _
    (fun x => rfl))

lemma dpAux_pow_weight {N : ℕ} (t : ℝ) (Z : PauliString N) :
    t ^ weight Z = ∏ i, (if Z i = Letter.I then (1 : ℝ) else t) := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
  rfl

/-- K as a product -/
lemma dpAux_K {N : ℕ} (t : ℝ) (x y x' y' : Bits N) :
    ∑ Z : PauliString N, ((t ^ weight Z : ℝ) : ℂ) *
      (DirectFidelity.State.W (fun j => (Z j).index) y x *
        (starRingEnd ℂ) (DirectFidelity.State.W (fun j => (Z j).index) y' x')) =
      ((∏ i, dpKr t (y i) (x i) (y' i) (x' i) : ℝ) : ℂ) := by
  have hterm : ∀ Z : PauliString N, ((t ^ weight Z : ℝ) : ℂ) *
      (DirectFidelity.State.W (fun j => (Z j).index) y x *
        (starRingEnd ℂ) (DirectFidelity.State.W (fun j => (Z j).index) y' x')) =
      ∏ i, ((if Z i = Letter.I then (1 : ℂ) else (t : ℂ)) *
        DirectFidelity.State.pauli1 (Z i).index (y i) (x i) *
        (starRingEnd ℂ) (DirectFidelity.State.pauli1 (Z i).index (y' i) (x' i))) := by
    intro Z
    rw [dpAux_pow_weight, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    unfold DirectFidelity.State.W
    rw [map_prod]
    push_cast
    rw [← mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (L : Letter) => (if L = Letter.I then (1 : ℂ) else (t : ℂ)) *
        DirectFidelity.State.pauli1 L.index (y i) (x i) *
        (starRingEnd ℂ) (DirectFidelity.State.pauli1 L.index (y' i) (x' i)))]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  exact dpAux_letter_id t _ _ _ _

lemma dpAux_sum1 (t : ℝ) (c e : Fin 2) : ∑ a : Fin 2, ∑ b : Fin 2, dpKr t a c e b = 1 + t := by
  fin_cases c <;> fin_cases e <;> simp [dpKr, Fin.sum_univ_two] <;> ring

lemma dpAux_sum2 (t : ℝ) (c e : Fin 2) : ∑ a : Fin 2, ∑ b : Fin 2, dpKr t c a b e = 1 + t := by
  fin_cases c <;> fin_cases e <;> simp [dpKr, Fin.sum_univ_two] <;> ring

lemma dpAux_kr_nonneg (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (b a e c : Fin 2) :
    0 ≤ dpKr t b a e c := by
  unfold dpKr
  have h1 : 0 ≤ 1 - t := by linarith
  positivity

lemma dpAux_dbl {β : Type*} [Fintype β] (A B : β → ℝ) (c : ℝ) :
    ∑ a, ∑ b, A a * B b * c = (∑ a, A a) * (∑ b, B b) * c := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]

lemma dpAux_dbl' {β : Type*} [Fintype β] (A B : β → ℝ) (c : ℝ) :
    ∑ a, ∑ b, B b * A a * c = (∑ a, A a) * (∑ b, B b) * c := by
  rw [← dpAux_dbl]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma dpAux_entry {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ)
    (h : σ.PosSemidef) (a b : n) :
    Complex.normSq (σ a b) ≤ (σ a a).re * (σ b b).re := by
  have hs := (h.submatrix ![a, b]).det_nonneg
  rw [Matrix.det_fin_two] at hs
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  have hH := h.1
  have hba : σ b a = starRingEnd ℂ (σ a b) := by
    have := congrFun (congrFun hH b) a
    simp only [Matrix.conjTranspose_apply] at this
    rw [← this]; simp
  have haa : (σ a a).im = 0 := by
    have := congrFun (congrFun hH a) a
    simp only [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have hbb : (σ b b).im = 0 := by
    have := congrFun (congrFun hH b) b
    simp only [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  rw [hba, Complex.mul_conj] at hs
  have := (Complex.le_def.1 hs).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, haa, hbb, mul_zero, sub_zero,
    Complex.ofReal_re] at this
  linarith

lemma dpAux_amgm {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ)
    (h : σ.PosSemidef) (x y x' y' : n) :
    ‖σ x y‖ * ‖σ x' y'‖ ≤
      ((σ x x).re * (σ y' y').re + (σ y y).re * (σ x' x').re) / 2 := by
  have d : ∀ c, 0 ≤ (σ c c).re := fun c => (Complex.le_def.1 (h.diag_nonneg (i := c))).1
  have e1 := dpAux_entry σ h x y
  have e2 := dpAux_entry σ h x' y'
  rw [Complex.normSq_eq_norm_sq] at e1 e2
  have hp : (‖σ x y‖ * ‖σ x' y'‖) ^ 2 ≤
      ((σ x x).re * (σ y' y').re) * ((σ y y).re * (σ x' x').re) := by
    rw [mul_pow]
    have := mul_le_mul e1 e2 (sq_nonneg _) (mul_nonneg (d x) (d y))
    nlinarith
  have hu := mul_nonneg (d x) (d y')
  have hv := mul_nonneg (d y) (d x')
  have hpn : 0 ≤ ‖σ x y‖ * ‖σ x' y'‖ := by positivity
  nlinarith [sq_nonneg ((σ x x).re * (σ y' y').re - (σ y y).re * (σ x' x').re)]

theorem solution {N : ℕ} (σ : Op N) (hσ : WildeQIT.IsDensityOperator σ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ Z : PauliString N, t ^ (weight Z) * coeff σ Z ^ 2 ≤ ((1 + t) / 2) ^ N := by
  set T : PauliString N → ℂ := fun Z =>
    (σ * DirectFidelity.State.W (fun j => (Z j).index)).trace with hTdef
  have h2pos : (0 : ℝ) < 2 ^ N := by positivity
  have hcoeff : ∀ Z, coeff σ Z ^ 2 ≤ Complex.normSq (T Z) / 2 ^ N := by
    intro Z
    have : coeff σ Z = (T Z).re / Real.sqrt (2 ^ N) := rfl
    rw [this, div_pow, Real.sq_sqrt h2pos.le]
    exact div_le_div_of_nonneg_right (by rw [sq]; exact Complex.re_sq_le_normSq _) h2pos.le
  -- expansion of T
  have hT : ∀ Z, T Z = ∑ x, ∑ y, σ x y * DirectFidelity.State.W (fun j => (Z j).index) y x := by
    intro Z; simp [hTdef, Matrix.trace, Matrix.mul_apply]
  have hd : ∀ c, 0 ≤ (σ c c).re := fun c => (Complex.le_def.1 (hσ.1.diag_nonneg (i := c))).1
  have htr : ∑ c, (σ c c).re = 1 := by
    have := congrArg Complex.re hσ.2
    simpa [Matrix.trace, Complex.re_sum] using this
  -- key
  have key : ∑ Z : PauliString N, t ^ weight Z * Complex.normSq (T Z) ≤ (1 + t) ^ N := by
    have e1 : ∑ Z : PauliString N, t ^ weight Z * Complex.normSq (T Z) =
        (∑ Z : PauliString N, ((t ^ weight Z : ℝ) : ℂ) * (T Z * (starRingEnd ℂ) (T Z))).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e2 : ∑ Z : PauliString N, ((t ^ weight Z : ℝ) : ℂ) * (T Z * (starRingEnd ℂ) (T Z)) =
        ∑ x : Bits N, ∑ x' : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
          σ x y * (starRingEnd ℂ) (σ x' y') *
            ((∏ i, dpKr t (y i) (x i) (y' i) (x' i) : ℝ) : ℂ) := by
      have hZ : ∀ Z : PauliString N, ((t ^ weight Z : ℝ) : ℂ) * (T Z * (starRingEnd ℂ) (T Z)) =
          ∑ x : Bits N, ∑ x' : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
            σ x y * (starRingEnd ℂ) (σ x' y') * (((t ^ weight Z : ℝ) : ℂ) *
              (DirectFidelity.State.W (fun j => (Z j).index) y x *
                (starRingEnd ℂ) (DirectFidelity.State.W (fun j => (Z j).index) y' x'))) := by
        intro Z
        rw [hT Z, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [map_mul]
        ring
      simp_rw [hZ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [← Finset.mul_sum, dpAux_K]
    set Kr : Bits N → Bits N → Bits N → Bits N → ℝ :=
      fun x x' y y' => ∏ i, dpKr t (y i) (x i) (y' i) (x' i) with hKr
    have hKr0 : ∀ x x' y y', 0 ≤ Kr x x' y y' := fun x x' y y' =>
      Finset.prod_nonneg fun i _ => dpAux_kr_nonneg t ht0 ht1 _ _ _ _
    rw [e1, e2]
    have e3 : (∑ x : Bits N, ∑ x' : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
          σ x y * (starRingEnd ℂ) (σ x' y') * ((Kr x x' y y' : ℝ) : ℂ)).re ≤
        ∑ x : Bits N, ∑ x' : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
          (((σ x x).re * (σ y' y').re + (σ y y).re * (σ x' x').re) / 2) * Kr x x' y y' := by
      simp only [Complex.re_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
      refine le_trans (Complex.re_le_norm _) ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hKr0 _ _ _ _)]
      exact mul_le_mul_of_nonneg_right (dpAux_amgm σ hσ.1 x y x' y') (hKr0 _ _ _ _)
    refine le_trans e3 (le_of_eq ?_)
    have split : ∀ x x' y y' : Bits N,
        (((σ x x).re * (σ y' y').re + (σ y y).re * (σ x' x').re) / 2) * Kr x x' y y' =
          ((σ x x).re * (σ y' y').re * Kr x x' y y') / 2 +
            ((σ y y).re * (σ x' x').re * Kr x x' y y') / 2 := by
      intros; ring
    simp_rw [split, Finset.sum_add_distrib, ← Finset.sum_div]
    have S1 : ∑ x : Bits N, ∑ x' : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
        (σ x x).re * (σ y' y').re * Kr x x' y y' = (1 + t) ^ N := by
      have : ∀ x : Bits N, ∑ x' : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
          (σ x x).re * (σ y' y').re * Kr x x' y y' =
          ∑ y' : Bits N, (σ x x).re * (σ y' y').re * (1 + t) ^ N := by
        intro x
        rw [Finset.sum_comm]
        rw [show (∑ y : Bits N, ∑ x' : Bits N, ∑ y' : Bits N,
            (σ x x).re * (σ y' y').re * Kr x x' y y') =
            ∑ y : Bits N, ∑ y' : Bits N, ∑ x' : Bits N,
            (σ x x).re * (σ y' y').re * Kr x x' y y' from
          Finset.sum_congr rfl fun y _ => Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        have := dpAux_pair_prod (fun i (b a : Fin 2) => dpKr t b (x i) (y' i) a)
        rw [hKr]
        simp only
        rw [this]
        simp_rw [dpAux_sum1]
        simp
      simp_rw [this]
      rw [dpAux_dbl (fun c => (σ c c).re) (fun c => (σ c c).re), htr]
      ring
    have S2 : ∑ x : Bits N, ∑ x' : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
        (σ y y).re * (σ x' x').re * Kr x x' y y' = (1 + t) ^ N := by
      rw [Finset.sum_comm]
      have : ∀ x' : Bits N, ∑ x : Bits N, ∑ y : Bits N, ∑ y' : Bits N,
          (σ y y).re * (σ x' x').re * Kr x x' y y' =
          ∑ y : Bits N, (σ y y).re * (σ x' x').re * (1 + t) ^ N := by
        intro x'
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        have := dpAux_pair_prod (fun i (a b : Fin 2) => dpKr t (y i) a b (x' i))
        rw [hKr]
        simp only
        rw [this]
        simp_rw [dpAux_sum2]
        simp
      simp_rw [this]
      rw [dpAux_dbl' (fun c => (σ c c).re) (fun c => (σ c c).re), htr]
      ring
    rw [S1, S2]; ring
  calc ∑ Z : PauliString N, t ^ (weight Z) * coeff σ Z ^ 2
      ≤ ∑ Z : PauliString N, t ^ (weight Z) * (Complex.normSq (T Z) / 2 ^ N) :=
        Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (hcoeff Z) (by positivity)
    _ = (∑ Z : PauliString N, t ^ weight Z * Complex.normSq (T Z)) / 2 ^ N := by
        rw [Finset.sum_div]; simp_rw [mul_div_assoc]
    _ ≤ (1 + t) ^ N / 2 ^ N := div_le_div_of_nonneg_right key h2pos.le
    _ = ((1 + t) / 2) ^ N := by rw [div_pow]
