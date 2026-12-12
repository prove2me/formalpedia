-- Prove2me | solution 1 for SymBoolFunc.pullIntegral_div_rootProd
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:38.666745+00:00
-- url     : https://prove2.me/submissions/e63919bd-8edb-4f9c-9416-4c64ebf4ca11

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Theorems.hex_8b.hex_1e.Thm_SymBoolFunc_pullIntegral_inv_rootProd
import Theorems.hex_31.hex_83.Thm_SymBoolFunc_pullIntegral_inv_sub

section

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

theorem mem_rectBdry_bot {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + z.im * I ∈ rectBdry z w := Or.inl ⟨Or.inl (by simp), by simpa using hx⟩

theorem mem_rectBdry_top {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + w.im * I ∈ rectBdry z w := Or.inl ⟨Or.inr (by simp), by simpa using hx⟩

theorem mem_rectBdry_right {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (w.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inr (by simp), by simpa using hy⟩

theorem mem_rectBdry_left {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (z.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inl (by simp), by simpa using hy⟩

theorem rectBdry_subset {z w : ℂ} : rectBdry z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  intro ζ hζ
  rcases hζ with ⟨h | h, hr⟩ | ⟨h | h, hi⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact left_mem_uIcc⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact right_mem_uIcc⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact left_mem_uIcc, hi⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact right_mem_uIcc, hi⟩

theorem intervalIntegrable_bot {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + z.im * I)) MeasureTheory.volume z.re w.re :=
  (hf.comp (by fun_prop) fun _ hx ↦ mem_rectBdry_bot hx).intervalIntegrable

theorem intervalIntegrable_top {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + w.im * I)) MeasureTheory.volume z.re w.re :=
  (hf.comp (by fun_prop) fun _ hx ↦ mem_rectBdry_top hx).intervalIntegrable

theorem intervalIntegrable_right {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ ↦ f (w.re + y * I)) MeasureTheory.volume z.im w.im :=
  (hf.comp (by fun_prop) fun _ hy ↦ mem_rectBdry_right hy).intervalIntegrable

theorem intervalIntegrable_left {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ ↦ f (z.re + y * I)) MeasureTheory.volume z.im w.im :=
  (hf.comp (by fun_prop) fun _ hy ↦ mem_rectBdry_left hy).intervalIntegrable

theorem rectIntegral_congr {f g : ℂ → ℂ} {z w : ℂ} (h : ∀ ζ ∈ rectBdry z w, f ζ = g ζ) :
    rectIntegral f z w = rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_congr fun x hx ↦ h _ (mem_rectBdry_bot hx),
    integral_congr fun x hx ↦ h _ (mem_rectBdry_top hx),
    integral_congr fun y hy ↦ h _ (mem_rectBdry_right hy),
    integral_congr fun y hy ↦ h _ (mem_rectBdry_left hy)]

theorem rectIntegral_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w))
    (hg : ContinuousOn g (rectBdry z w)) :
    rectIntegral (fun ζ ↦ f ζ + g ζ) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_add (intervalIntegrable_bot hf) (intervalIntegrable_bot hg),
    integral_add (intervalIntegrable_top hf) (intervalIntegrable_top hg),
    integral_add (intervalIntegrable_right hf) (intervalIntegrable_right hg),
    integral_add (intervalIntegrable_left hf) (intervalIntegrable_left hg)]
  ring

theorem rectIntegral_const_mul (a : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectIntegral (fun ζ ↦ a * f ζ) z w = a * rectIntegral f z w := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

theorem InRect.not_mem_bdry {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∉ rectBdry z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro (⟨h | h, -⟩ | ⟨h | h, -⟩) <;> linarith

theorem IsInsidePt.ne_on_bdry {φ : ℂ → ℂ} {z w c : ℂ} (h : IsInsidePt φ z w c) :
    ∀ ζ ∈ rectBdry z w, φ ζ ≠ c := by
  obtain ⟨ζc, hin, -, -, hne⟩ := h
  intro ζ hζ
  exact hne ζ (rectBdry_subset hζ) fun h ↦ hin.not_mem_bdry (h ▸ hζ)

section Pull

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

theorem continuousOn_deriv_of_open (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) : ContinuousOn (deriv φ) (rectBdry z w) :=
  ((hφ.deriv hU).continuousOn).mono (rectBdry_subset.trans hR)

end Pull

section Pull2

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

theorem continuousOn_pull (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {F : ℂ → ℂ} (hF : ContinuousOn (fun ζ ↦ F (φ ζ)) (rectBdry z w)) :
    ContinuousOn (fun ζ ↦ F (φ ζ) * deriv φ ζ) (rectBdry z w) :=
  hF.mul (continuousOn_deriv_of_open hU hφ hR)

theorem pullIntegral_add (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {F G : ℂ → ℂ} (hF : ContinuousOn (fun ζ ↦ F (φ ζ)) (rectBdry z w))
    (hG : ContinuousOn (fun ζ ↦ G (φ ζ)) (rectBdry z w)) :
    pullIntegral φ (fun ξ ↦ F ξ + G ξ) z w = pullIntegral φ F z w + pullIntegral φ G z w := by
  unfold pullIntegral
  rw [← rectIntegral_add (continuousOn_pull hU hφ hR hF) (continuousOn_pull hU hφ hR hG)]
  congr 1; funext ζ; ring

theorem pullIntegral_const_mul (a : ℂ) (F : ℂ → ℂ) :
    pullIntegral φ (fun ξ ↦ a * F ξ) z w = a * pullIntegral φ F z w := by
  unfold pullIntegral
  rw [← rectIntegral_const_mul]
  congr 1; funext ζ; ring

theorem pullIntegral_congr {F G : ℂ → ℂ} (h : ∀ ζ ∈ rectBdry z w, F (φ ζ) = G (φ ζ)) :
    pullIntegral φ F z w = pullIntegral φ G z w := by
  unfold pullIntegral
  exact rectIntegral_congr fun ζ hζ ↦ by rw [h ζ hζ]

end Pull2

open Polynomial in
theorem eval_rootProd (s : Multiset ℂ) (ξ : ℂ) :
    (rootProd s).eval ξ = (s.map fun c ↦ ξ - c).prod := by
  rw [rootProd, eval_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun c _ ↦ ?_; simp

theorem eval_rootProd_ne_zero {s : Multiset ℂ} {ξ : ℂ} (h : ∀ c ∈ s, ξ ≠ c) :
    (rootProd s).eval ξ ≠ 0 := by
  rw [eval_rootProd]
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp h0
  exact h c hc (sub_eq_zero.mp hc0)

open Polynomial in
theorem rootProd_cons (c : ℂ) (s : Multiset ℂ) : rootProd (c ::ₘ s) = (X - C c) * rootProd s := by
  simp [rootProd]

section Residues

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

theorem continuousOn_inv_rootProd (_hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) {s : Multiset ℂ} (hs : ∀ c ∈ s, IsInsidePt φ z w c) :
    ContinuousOn (fun ζ ↦ ((rootProd s).eval (φ ζ))⁻¹) (rectBdry z w) :=
  ContinuousOn.inv₀ ((rootProd s).continuous.comp_continuousOn
    (hφ.continuousOn.mono (rectBdry_subset.trans hR))) fun ζ hζ ↦
      eval_rootProd_ne_zero fun c hc ↦ (hs c hc).ne_on_bdry ζ hζ

end Residues

section Residues2

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

open Polynomial in
theorem continuousOn_div_rootProd (_hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) {s : Multiset ℂ} (hs : ∀ c ∈ s, IsInsidePt φ z w c) (P : ℂ[X]) :
    ContinuousOn (fun ζ ↦ P.eval (φ ζ) / (rootProd s).eval (φ ζ)) (rectBdry z w) :=
  (P.continuous.comp_continuousOn (hφ.continuousOn.mono (rectBdry_subset.trans hR))).div
    ((rootProd s).continuous.comp_continuousOn (hφ.continuousOn.mono (rectBdry_subset.trans hR)))
    fun ζ hζ ↦ eval_rootProd_ne_zero fun c hc ↦ (hs c hc).ne_on_bdry ζ hζ

open Polynomial in
/-- The sum of the residues: `∮_Γ P/Ω dξ = 2πi [ξ^{k-1}] P` for `deg P < k = deg Ω`, all roots of
`Ω` inside `Γ`. -/
theorem pullIntegral_div_rootProd__sol (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) :
    ∀ s : Multiset ℂ, (∀ c ∈ s, IsInsidePt φ z w c) → ∀ P : ℂ[X],
      P.natDegree < Multiset.card s →
      pullIntegral φ (fun ξ ↦ P.eval ξ / (rootProd s).eval ξ) z w =
        2 * π * I * P.coeff (Multiset.card s - 1) := by
  intro s
  induction s using Multiset.induction with
  | empty => intro _ P hP; simp at hP
  | cons c s₁ ih =>
    intro hs P hP
    have hc := hs c (Multiset.mem_cons_self _ _)
    have hs₁ : ∀ d ∈ s₁, IsInsidePt φ z w d := fun d hd ↦ hs d (Multiset.mem_cons_of_mem hd)
    rw [Multiset.card_cons] at hP ⊢
    by_cases h0 : s₁ = 0
    · subst h0
      have hP0 : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (by simpa using hP)
      have e : rootProd (c ::ₘ 0) = X - C c := by simp [rootProd]
      rw [pullIntegral_congr (G := fun ξ ↦ P.coeff 0 * (ξ - c)⁻¹) (fun ζ _ ↦ by
        rw [e, hP0]; simp [div_eq_mul_inv]), pullIntegral_const_mul,
        pullIntegral_inv_sub hU hφ hR hc]
      simp; ring
    · have hcard : 1 ≤ Multiset.card s₁ := Multiset.card_pos.mpr h0
      set S := P /ₘ (X - C c) with hS
      have hPS : P = (X - C c) * S + C (P.eval c) := by
        have := modByMonic_add_div P (X - C c)
        rw [modByMonic_X_sub_C_eq_C_eval] at this
        rw [hS]; linear_combination -this
      have hSdeg : S.natDegree < Multiset.card s₁ := by
        rw [hS, natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]; omega
      have hbdry : ∀ ζ ∈ rectBdry z w, P.eval (φ ζ) / (rootProd (c ::ₘ s₁)).eval (φ ζ) =
          S.eval (φ ζ) / (rootProd s₁).eval (φ ζ) +
            P.eval c * ((rootProd (c ::ₘ s₁)).eval (φ ζ))⁻¹ := by
        intro ζ hζ
        have h1 : φ ζ - c ≠ 0 := sub_ne_zero.mpr (hc.ne_on_bdry ζ hζ)
        have h2 : (rootProd s₁).eval (φ ζ) ≠ 0 :=
          eval_rootProd_ne_zero fun d hd ↦ (hs₁ d hd).ne_on_bdry ζ hζ
        rw [rootProd_cons, eval_mul]
        conv_lhs => rw [hPS]
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
        field_simp
      rw [pullIntegral_congr (G := fun ξ ↦ S.eval ξ / (rootProd s₁).eval ξ +
          P.eval c * ((rootProd (c ::ₘ s₁)).eval ξ)⁻¹) hbdry,
        pullIntegral_add hU hφ hR (F := fun ξ ↦ S.eval ξ / (rootProd s₁).eval ξ)
          (G := fun ξ ↦ P.eval c * ((rootProd (c ::ₘ s₁)).eval ξ)⁻¹)
          (continuousOn_div_rootProd hU hφ hR hs₁ S)
          (continuousOn_const.mul (continuousOn_inv_rootProd hU hφ hR hs)),
        pullIntegral_const_mul, ih hs₁ S hSdeg,
        pullIntegral_inv_rootProd hU hφ hR (Multiset.card s₁ + 1) (by omega) _
          (by rw [Multiset.card_cons]) hs, mul_zero, add_zero]
      congr 1
      rw [hPS, coeff_add, coeff_C, ite_eq_right (by omega), add_zero,
        show Multiset.card s₁ + 1 - 1 = (Multiset.card s₁ - 1) + 1 by omega, coeff_X_sub_C_mul,
        show Multiset.card s₁ - 1 + 1 = Multiset.card s₁ by omega,
        coeff_eq_zero_of_natDegree_lt hSdeg, mul_zero, sub_zero]

end Residues2

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.pullIntegral_div_rootProd__sol := @SymBoolFunc.pullIntegral_div_rootProd__sol
