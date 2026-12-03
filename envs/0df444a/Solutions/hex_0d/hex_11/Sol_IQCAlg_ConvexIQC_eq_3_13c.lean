-- Prove2me | solution 1 for IQCAlg.ConvexIQC.eq_3_13c
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:58.882059+00:00
-- url     : https://prove2.me/submissions/b31a5182-e875-4f2e-8ae2-8d46775f6acc

/-
Adapted from the accepted public proof of IQCAlg.ConvexIQC.lemma_10
by Prove2Me user carlok, submission d4841b25-2076-4c8e-a22c-decdd334eb2f.
The source is distributed by Prove2Me under Apache-2.0.
The analytic helper lemmas are retained with their original namespace.
This file supplies a direct proof of the separately listed equation.
-/

import Mathlib
import Definitions.hex_37.hex_88.Def_IQCAlg_ConvexIQC_Setting

open scoped InnerProductSpace

namespace RRAux_IQCAlg_ConvexIQC_lemma_10

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem line_hasDerivAt {φ : F → ℝ} {x v : F} {t : ℝ} (h : DifferentiableAt ℝ φ (x + t • v)) :
    HasDerivAt (fun s : ℝ => φ (x + s • v)) ⟪gradient φ (x + t • v), v⟫_ℝ t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have h2 := h.hasGradientAt.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s : ℝ => φ (x + s • v))
      ((InnerProductSpace.toDual ℝ F (gradient φ (x + t • v))) v) t := h2
  rwa [InnerProductSpace.toDual_apply_apply] at h3

theorem convex_line {S : Set F} {φ : F → ℝ} (hφ : ConvexOn ℝ S φ) {x y : F} (hx : x ∈ S)
    (hy : y ∈ S) : ConvexOn ℝ (Set.Icc 0 1) (fun s : ℝ => φ (x + s • (y - x))) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro a ha b hb α β hα hβ hαβ
  have h := hφ.2 (hφ.1.add_smul_sub_mem hx hy ha) (hφ.1.add_smul_sub_mem hx hy hb) hα hβ hαβ
  obtain rfl : β = 1 - α := by linarith
  have he : x + (α * a + (1 - α) * b) • (y - x)
      = α • (x + a • (y - x)) + (1 - α) • (x + b • (y - x)) := by module
  simpa [he] using h

theorem convex_first_order_line {S : Set F} {φ : F → ℝ} (hφ : ConvexOn ℝ S φ) {x y : F}
    (hx : x ∈ S) (hy : y ∈ S) {D : ℝ}
    (hD : HasDerivAt (fun s : ℝ => φ (x + s • (y - x))) D 0) : φ x + D ≤ φ y := by
  have h := (convex_line hφ hx hy).le_slope_of_hasDerivAt (x := 0) (y := 1)
    (by simp) (by simp) one_pos hD
  rw [slope_def_field] at h
  simp at h
  linarith

theorem convex_first_order {S : Set F} {φ : F → ℝ} (hφ : ConvexOn ℝ S φ) {x y : F}
    (hx : x ∈ S) (hy : y ∈ S) (hd : DifferentiableAt ℝ φ x) :
    φ x + ⟪gradient φ x, y - x⟫_ℝ ≤ φ y := by
  have hd' : DifferentiableAt ℝ φ (x + (0:ℝ) • (y - x)) := by simpa using hd
  have := line_hasDerivAt hd'
  simp only [zero_smul, add_zero] at this
  exact convex_first_order_line hφ hx hy this

theorem descent {S : Set F} (hS : Convex ℝ S) {φ : F → ℝ}
    (hd : ∀ z ∈ S, DifferentiableAt ℝ φ z) {L : ℝ}
    (hL : ∀ u ∈ S, ∀ w ∈ S, ‖gradient φ u - gradient φ w‖ ≤ L * ‖u - w‖) {x y : F}
    (hx : x ∈ S) (hy : y ∈ S) :
    φ y ≤ φ x + ⟪gradient φ x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x with hv
  let h : ℝ → ℝ := fun s => φ (x + s • v) - s * ⟪gradient φ x, v⟫_ℝ - L / 2 * s ^ 2 * ‖v‖ ^ 2
  have hmem : ∀ s ∈ Set.Icc (0:ℝ) 1, x + s • v ∈ S := fun s hs => hS.add_smul_sub_mem hx hy hs
  have hder : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt h
      (⟪gradient φ (x + s • v), v⟫_ℝ - ⟪gradient φ x, v⟫_ℝ - L * s * ‖v‖ ^ 2) s := by
    intro s hs
    have h1 := line_hasDerivAt (hd _ (hmem s hs))
    have h2 := (hasDerivAt_id s).mul_const ⟪gradient φ x, v⟫_ℝ
    have h3 := ((hasDerivAt_pow 2 s).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
    have h4 := (h1.sub h2).sub h3
    have e : ⟪gradient φ (x + s • v), v⟫_ℝ - 1 * ⟪gradient φ x, v⟫_ℝ
        - L / 2 * ((2:ℕ) * s ^ (2 - 1)) * ‖v‖ ^ 2
        = ⟪gradient φ (x + s • v), v⟫_ℝ - ⟪gradient φ x, v⟫_ℝ - L * s * ‖v‖ ^ 2 := by
      push_cast; ring
    rw [e] at h4
    exact h4
  have hanti : AntitoneOn h (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    · intro s hs; exact (hder s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hder s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hs0 : 0 ≤ s := hs'.1
      have hc := real_inner_le_norm (gradient φ (x + s • v) - gradient φ x) v
      have hl := hL _ (hmem s hs') x hx
      have hn : ‖x + s • v - x‖ = s * ‖v‖ := by
        simp [norm_smul, abs_of_nonneg hs0]
      rw [hn] at hl
      rw [← inner_sub_left]
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hl hv0]
  have := hanti (by simp : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) (by simp : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)
    zero_le_one
  simp only [h, one_smul, zero_smul, add_zero, zero_mul, one_mul, one_pow, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
  have hxy : x + v = y := by rw [hv]; abel
  rw [hxy] at this
  linarith

-- Cocoercivity from the two-sided first-order bounds.
theorem coco {G : F → ℝ} {a : F → F} {L : ℝ} (hL : 0 < L)
    (hlow : ∀ x z, G x + ⟪a x, z - x⟫_ℝ ≤ G z)
    (hup : ∀ x z, G z ≤ G x + ⟪a x, z - x⟫_ℝ + L / 2 * ‖z - x‖ ^ 2) (x y : F) :
    G x + ⟪a x, y - x⟫_ℝ + ‖a y - a x‖ ^ 2 / (2 * L) ≤ G y := by
  set w := a y - a x
  set z := y - (1 / L) • w
  have h1 := hlow x z
  have h2 := hup y z
  have ez1 : z - x = (y - x) - (1 / L) • w := by simp only [z]; abel
  have ez2 : z - y = -((1 / L) • w) := by simp only [z]; abel
  rw [ez1, inner_sub_right, inner_smul_right] at h1
  rw [ez2, inner_neg_right, inner_smul_right, norm_neg, norm_smul] at h2
  have hw : ⟪a y, w⟫_ℝ - ⟪a x, w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / L)] at h2
  have hw' : 1 / L * ⟪a y, w⟫_ℝ - 1 / L * ⟪a x, w⟫_ℝ = 1 / L * ‖w‖ ^ 2 := by
    rw [← mul_sub, hw]
  have key : G x + ⟪a x, y - x⟫_ℝ + 1 / L * ‖w‖ ^ 2 - L / 2 * (1 / L * ‖w‖) ^ 2 ≤ G y := by
    linarith
  have e : 1 / L * ‖w‖ ^ 2 - L / 2 * (1 / L * ‖w‖) ^ 2 = ‖w‖ ^ 2 / (2 * L) := by
    field_simp; ring
  linarith


theorem coco2 {G : F → ℝ} {a : F → F} {L : ℝ} (hL : 0 < L)
    (hlow : ∀ x z, G x + ⟪a x, z - x⟫_ℝ ≤ G z)
    (hup : ∀ x z, G z ≤ G x + ⟪a x, z - x⟫_ℝ + L / 2 * ‖z - x‖ ^ 2) (x y : F) :
    ‖a y - a x‖ ^ 2 / 2 ≤ L * (G y - G x - ⟪a x, y - x⟫_ℝ) := by
  have h := coco hL hlow hup x y
  have h2 : ‖a y - a x‖ ^ 2 / (2 * L) ≤ G y - G x - ⟪a x, y - x⟫_ℝ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hL.le
  have e : L * (‖a y - a x‖ ^ 2 / (2 * L)) = ‖a y - a x‖ ^ 2 / 2 := by
    field_simp
  linarith

end RRAux_IQCAlg_ConvexIQC_lemma_10

open RRAux_IQCAlg_ConvexIQC_lemma_10 in
open IQCAlg.ConvexIQC in
theorem solution {d : ℕ} (f : E d → ℝ) (L : ℝ) (hL : 0 < L) (hdiff : ContDiff ℝ 1 f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hlip : ∀ x y : E d, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    ∀ x y : E d,
      f x + ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y := by
  intro x y
  have hd : Differentiable ℝ f := hdiff.differentiable (by norm_num)
  have hlow : ∀ u z : E d, f u + ⟪gradient f u, z - u⟫_ℝ ≤ f z := by
    intro u z
    exact convex_first_order hconv (Set.mem_univ u) (Set.mem_univ z) (hd u)
  have hup : ∀ u z : E d,
      f z ≤ f u + ⟪gradient f u, z - u⟫_ℝ + L / 2 * ‖z - u‖ ^ 2 := by
    intro u z
    exact descent (S := Set.univ) convex_univ (φ := f) (fun v _ => hd v)
      (L := L) (fun v _ w _ => hlip v w) (Set.mem_univ u) (Set.mem_univ z)
  have h := coco hL hlow hup x y
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using h

#print axioms solution
