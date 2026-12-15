-- Prove2me | solution 1 for GloriaOtto.Variance.definition_2_7_green_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:16:09.184483+00:00
-- url     : https://prove2.me/submissions/00dd02f3-21da-4430-ac7a-fe80ce9f62d9

import Mathlib
import Definitions.hex_80.hex_f4.Def_GloriaOtto_Variance_Setup

open MeasureTheory ProbabilityTheory

open GloriaOtto.Variance

noncomputable section

namespace GOaux

abbrev E (d : ℕ) := lp (fun _ : Site d => ℝ) 2

lemma memℓp_two_iff {ι : Type*} (f : ι → ℝ) : Memℓp f 2 ↔ Summable (fun x => f x ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

lemma summable_sq {d : ℕ} (f : E d) : Summable (fun x => f x ^ 2) :=
  (memℓp_two_iff _).1 f.2

lemma norm_sq_eq {d : ℕ} (f : E d) : ‖f‖ ^ 2 = ∑' x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  congr 1; funext x; simp [sq]

def Gfun {d : ℕ} (a : Edge d → ℝ) (i : Fin d) (f : Site d → ℝ) : Site d → ℝ :=
  fun x => Real.sqrt (a (x, i)) * (f (x + unit i) - f x)

lemma Gfun_bound {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d)
    (f : Site d → ℝ) (x : Site d) :
    Gfun a i f x ^ 2 ≤ 2 * β * (f (x + unit i) ^ 2 + f x ^ 2) := by
  have h1 := (ha (x, i)).1
  have h2 := (ha (x, i)).2
  have h0 : 0 ≤ a (x, i) := by linarith
  unfold Gfun
  rw [mul_pow, Real.sq_sqrt h0]
  have : a (x, i) * (f (x + unit i) - f x) ^ 2 ≤ β * (f (x + unit i) - f x) ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  nlinarith [sq_nonneg (f (x + unit i) + f x), mul_nonneg (by linarith : (0:ℝ) ≤ β) (sq_nonneg (f (x + unit i) + f x))]

lemma summable_shift {d : ℕ} (f : E d) (i : Fin d) : Summable (fun x => f (x + unit i) ^ 2) :=
by
  have h := ((Equiv.addRight (unit i)).summable_iff (f := fun x : Site d => (f : Site d → ℝ) x ^ 2)).2
    (summable_sq f)
  exact h

lemma tsum_shift {d : ℕ} (f : E d) (i : Fin d) : ∑' x, f (x + unit i) ^ 2 = ∑' x, f x ^ 2 :=
  (Equiv.addRight (unit i)).tsum_eq (fun x : Site d => (f : Site d → ℝ) x ^ 2)

lemma Gfun_mem {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d)
    (f : E d) : Memℓp (Gfun a i f) 2 := by
  rw [memℓp_two_iff]
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg _) (fun x => Gfun_bound hα ha i f x) ?_
  exact ((summable_shift f i).add (summable_sq f)).mul_left _

def GLin {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d) :
    E d →ₗ[ℝ] E d where
  toFun f := ⟨Gfun a i f, Gfun_mem hα ha i f⟩
  map_add' f g := by
    apply Subtype.ext; funext x
    show Gfun a i (⇑(f + g)) x = Gfun a i f x + Gfun a i g x
    simp only [Gfun, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c f := by
    apply Subtype.ext; funext x
    show Gfun a i (⇑(c • f)) x = c * Gfun a i f x
    simp only [Gfun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

def G {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d) :
    E d →L[ℝ] E d :=
  (GLin hα ha i).mkContinuous (4 * β + 1) (by
    intro f
    have hβ : 0 ≤ β := by have := ha (0, i); linarith [this.1, this.2]
    have h1 : ‖GLin hα ha i f‖ ^ 2 ≤ 4 * β * ‖f‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      calc ∑' x, (GLin hα ha i f) x ^ 2 ≤ ∑' x, 2 * β * (f (x + unit i) ^ 2 + f x ^ 2) :=
            Summable.tsum_le_tsum (fun x => Gfun_bound hα ha i f x)
              ((memℓp_two_iff _).1 (Gfun_mem hα ha i f))
              (((summable_shift f i).add (summable_sq f)).mul_left _)
        _ = 4 * β * ∑' x, f x ^ 2 := by
            rw [tsum_mul_left, (summable_shift f i).tsum_add (summable_sq f), tsum_shift]; ring
    have h2 : ‖GLin hα ha i f‖ ^ 2 ≤ ((4 * β + 1) * ‖f‖) ^ 2 := by
      nlinarith [sq_nonneg ‖f‖, mul_nonneg hβ (sq_nonneg ‖f‖), mul_nonneg (mul_nonneg hβ hβ) (sq_nonneg ‖f‖)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h2)

lemma G_apply {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d)
    (f : E d) (x : Site d) : G hα ha i f x = Real.sqrt (a (x, i)) * (f (x + unit i) - f x) := rfl

def B {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ) :
    E d →L[ℝ] E d →L[ℝ] ℝ :=
  T⁻¹ • innerSL ℝ + ∑ i, (innerSL ℝ).bilinearComp (G hα ha i) (G hα ha i)

lemma B_apply {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (u v : E d) :
    B hα ha T u v = T⁻¹ * inner ℝ u v + ∑ i, inner ℝ (G hα ha i u) (G hα ha i v) := by
  simp only [B, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  rfl

lemma B_hasSum {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (u v : E d) :
    HasSum (fun x => T⁻¹ * u x * v x) (T⁻¹ * inner ℝ u v) ∧
    HasSum (fun x => ∑ i, grad v x i * a (x, i) * grad u x i)
      (∑ i, inner ℝ (G hα ha i u) (G hα ha i v)) := by
  constructor
  · have := (lp.hasSum_inner u v).mul_left T⁻¹
    have e : (fun x => T⁻¹ * u x * v x) = fun i => T⁻¹ * inner ℝ (u i) (v i) := by
      funext x; simp; ring
    rw [e]; exact this
  · refine hasSum_sum (fun i _ => ?_)
    have := lp.hasSum_inner (𝕜 := ℝ) (G hα ha i u) (G hα ha i v)
    have e : (fun x => grad v x i * a (x, i) * grad u x i)
        = fun x => inner ℝ (G hα ha i u x) (G hα ha i v x) := by
      funext x
      have h0 : 0 ≤ a (x, i) := by linarith [(ha (x, i)).1]
      simp only [G_apply, grad]
      simp
      have := Real.mul_self_sqrt h0
      linear_combination (-(v (x + unit i) - v x) * (u (x + unit i) - u x)) * this
    rw [e]; exact this

lemma B_tsum {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (u v : E d) :
    ∑' x, T⁻¹ * u x * v x + ∑' x, ∑ i, grad v x i * a (x, i) * grad u x i = B hα ha T u v := by
  rw [B_apply, (B_hasSum hα ha T u v).1.tsum_eq, (B_hasSum hα ha T u v).2.tsum_eq]

lemma B_coercive {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (hT : 0 < T) (u : E d) : T⁻¹ * ‖u‖ * ‖u‖ ≤ B hα ha T u u := by
  rw [B_apply, real_inner_self_eq_norm_sq]
  have : 0 ≤ ∑ i, inner ℝ (G hα ha i u) (G hα ha i u) :=
    Finset.sum_nonneg (fun i _ => real_inner_self_nonneg)
  nlinarith

end GOaux

open GOaux

theorem solution (d : ℕ) (hd : 2 ≤ d) (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) :
    ∀ a : Edge d → ℝ, InA α β a → ∀ T : ℝ, 0 < T → ∀ y : Site d,
      ∃! g : Site d → ℝ, IsGreen a T y g := by
  intro a ha T hT y
  have hco : IsCoercive (B hα ha T) := ⟨T⁻¹, inv_pos.2 hT, B_coercive hα ha T hT⟩
  have key : ∀ (g : E d), IsGreen a T y g ↔ ∀ v : E d, B hα ha T g v = v y := by
    intro g
    constructor
    · intro h v
      rw [← B_tsum]; exact h.2 v (summable_sq v)
    · intro h
      refine ⟨summable_sq g, fun v hv => ?_⟩
      have := h ⟨v, (memℓp_two_iff v).2 hv⟩
      rw [← B_tsum] at this; exact this
  let δ : E d := lp.single 2 y (1 : ℝ)
  have hδ : ∀ v : E d, inner ℝ δ v = v y := by
    intro v
    simp [δ, lp.inner_single_left]
  refine ⟨(hco.continuousLinearEquivOfBilin.symm δ : E d), ?_, ?_⟩
  · refine (key _).2 ?_
    intro v
    rw [← IsCoercive.continuousLinearEquivOfBilin_apply hco, ContinuousLinearEquiv.apply_symm_apply, hδ]
  · intro g hg
    have hgm : Memℓp g 2 := (memℓp_two_iff g).2 hg.1
    set g' : E d := ⟨g, hgm⟩
    have h1 : ∀ v : E d, B hα ha T g' v = v y := (key g').1 hg
    have h2 : hco.continuousLinearEquivOfBilin g' = δ := by
      apply ext_inner_right ℝ
      intro v
      rw [IsCoercive.continuousLinearEquivOfBilin_apply, h1, hδ]
    rw [← h2, ContinuousLinearEquiv.symm_apply_apply]
