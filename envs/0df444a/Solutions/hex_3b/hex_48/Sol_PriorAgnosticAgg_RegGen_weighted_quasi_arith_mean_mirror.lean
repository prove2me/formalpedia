-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_quasi_arith_mean_mirror
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:57:07.570105+00:00
-- url     : https://prove2.me/submissions/4255e4e8-2363-46f4-8667-809cf8de088c

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
import Theorems.hex_51.hex_65.Thm_PriorAgnosticAgg_RegGen_weighted_quasi_arith_mean
import Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq

universe u

namespace PriorAgnosticAgg

/-- **Mirrored criterion for weighted quasi-arithmetic means.** Let `g` be strictly increasing and
concave on `[0,1]`, with `s ↦ g(1 - s^{1/4})` convex on `[0,1]`. Any measurable `f` with values in
`[0,1]` solving `g(f(x₁,x₂)) = w g(x₁) + (1-w) g(x₂)` on `[0,1]²` is general-minimax. -/
theorem RegGen_weighted_quasi_arith_mean_mirror_aux (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (g : ℝ → ℝ)
    (hg : StrictMonoOn g (Set.Icc (0:ℝ) 1)) (hcc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) g)
    (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun s => g (1 - s ^ (1 / 4 : ℝ))))
    (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hf01 : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f x₁ x₂ ∈ Set.Icc (0:ℝ) 1)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, g (f x₁ x₂) = w * g x₁ + (1 - w) * g x₂) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have mem1 : ∀ t ∈ Set.Icc (0:ℝ) 1, 1 - t ∈ Set.Icc (0:ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- mirrored generator and aggregator
  set g' : ℝ → ℝ := fun t => -g (1 - t) with hg'
  set f' : ℝ → ℝ → ℝ := fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂) with hf'
  have hg'm : StrictMonoOn g' (Set.Icc (0:ℝ) 1) := by
    intro a ha b hb hab
    simp only [hg', neg_lt_neg_iff]
    exact hg (mem1 b hb) (mem1 a ha) (by linarith)
  have hg'cv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) g' := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro a ha b hb α β hα hβ hαβ
    have h := hcc.2 (mem1 a ha) (mem1 b hb) hα hβ hαβ
    simp only [smul_eq_mul, hg'] at h ⊢
    have e : 1 - (α * a + β * b) = α * (1 - a) + β * (1 - b) := by linear_combination -hαβ
    rw [e]; linarith
  have hg'cc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fun s => g' (s ^ (1 / 4 : ℝ))) := by
    have := hcv.neg
    refine this.congr ?_
    intro s _; simp [hg']
  have hf'm : Measurable (Function.uncurry f') := by
    have : Function.uncurry f' = (fun p : ℝ × ℝ => 1 - Function.uncurry f (1 - p.1, 1 - p.2)) := by
      funext p; rfl
    rw [this]
    exact measurable_const.sub (hfm.comp (by fun_prop))
  have hf'01 : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f' x₁ x₂ ∈ Set.Icc (0:ℝ) 1 :=
    fun x₁ h₁ x₂ h₂ => mem1 _ (hf01 _ (mem1 x₁ h₁) _ (mem1 x₂ h₂))
  have hf'g : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      g' (f' x₁ x₂) = w * g' x₁ + (1 - w) * g' x₂ := by
    intro x₁ h₁ x₂ h₂
    simp only [hg', hf', sub_sub_cancel]
    rw [hfg _ (mem1 x₁ h₁) _ (mem1 x₂ h₂)]; ring
  have h1 := RegGen_weighted_quasi_arith_mean.{u} w hw0 hw1 g' hg'm hg'cv hg'cc f' hf'm hf'01 hf'g
  have h2 := (Reg_relabel_eq.{u} f (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)).2
  unfold RegGen at h1 ⊢
  rw [← h2]; exact h1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (g : ℝ → ℝ)
    (hg : StrictMonoOn g (Set.Icc (0:ℝ) 1)) (hcc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) g)
    (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun s => g (1 - s ^ (1 / 4 : ℝ))))
    (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hf01 : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f x₁ x₂ ∈ Set.Icc (0:ℝ) 1)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, g (f x₁ x₂) = w * g x₁ + (1 - w) * g x₂) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_weighted_quasi_arith_mean_mirror_aux.{u} w hw0 hw1 g hg hcc hcv f hfm hf01 hfg
