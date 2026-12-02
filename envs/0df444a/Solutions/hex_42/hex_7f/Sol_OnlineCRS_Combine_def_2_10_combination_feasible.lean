-- Prove2me | solution 1 for OnlineCRS.Combine.def_2_10_combination_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:53:37.919805+00:00
-- url     : https://prove2.me/submissions/fd4673de-856b-43e7-8e37-797d00867fb4

import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_56.hex_10.Def_OnlineCRS_Combine_DownClosed
import Definitions.hex_af.hex_83.Def_OnlineCRS_Combine_indicatorVec
import Definitions.hex_15.hex_77.Def_OnlineCRS_Combine_IsRelaxation
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
/- Helpers adapted from the verified public submission 33ca7ed3-cacd-45a6-afd0-c612eef828f4 by Nickrobbins95, for Theorem 1.9 of Feldman, Svensson and Zenklusen. -/
namespace MaxA3bCombine
open OnlineCRS.Combine
variable {N : Type*} [Fintype N] [DecidableEq N]
/-- binary points -/
def Bin (N : Type*) : Set (N → ℝ) := {y | ∀ e, y e = 0 ∨ y e = 1}

lemma indicatorVec_injective : Function.Injective (indicatorVec (N := N)) := by
  intro I J h
  ext e
  have := congrFun h e
  unfold indicatorVec at this
  by_cases hI : e ∈ I <;> by_cases hJ : e ∈ J <;> simp_all

lemma indicatorVec_mem_Icc (I : Finset N) : indicatorVec I ∈ Set.Icc (0 : N → ℝ) 1 := by
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> unfold indicatorVec <;> split_ifs <;> norm_num

lemma convexHull_inter_bin (F : Finset (Finset N)) :
    convexHull ℝ (indicatorVec '' (F : Set (Finset N))) ∩ {y | ∀ e, y e = 0 ∨ y e = 1} =
      indicatorVec '' (F : Set (Finset N)) := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hbin⟩
    apply extremePoints_convexHull_subset (𝕜 := ℝ)
    have hcube : convexHull ℝ (indicatorVec '' (F : Set (Finset N))) ⊆ Set.Icc (0 : N → ℝ) 1 :=
      convexHull_min (by rintro _ ⟨I, _, rfl⟩; exact indicatorVec_mem_Icc I) (convex_Icc _ _)
    refine ⟨hy, ?_⟩
    intro x₁ hx₁ x₂ hx₂ hseg
    obtain ⟨a, c, ha, hc, hac, hxy⟩ := hseg
    have c1 := hcube hx₁
    have c2 := hcube hx₂
    have pt : ∀ e, x₁ e = y e ∧ x₂ e = y e := by
      intro e
      have he := congrFun hxy e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
      have l1 : 0 ≤ x₁ e := c1.1 e
      have u1 : x₁ e ≤ 1 := c1.2 e
      have l2 : 0 ≤ x₂ e := c2.1 e
      have u2 : x₂ e ≤ 1 := c2.2 e
      rcases hbin e with h0 | h1
      · rw [h0] at he ⊢
        have p1 : 0 ≤ a * x₁ e := mul_nonneg ha.le l1
        have p2 : 0 ≤ c * x₂ e := mul_nonneg hc.le l2
        have q1 : a * x₁ e = 0 := by linarith
        have q2 : c * x₂ e = 0 := by linarith
        exact ⟨(mul_eq_zero.mp q1).resolve_left ha.ne', (mul_eq_zero.mp q2).resolve_left hc.ne'⟩
      · rw [h1] at he ⊢
        have p1 : 0 ≤ a * (1 - x₁ e) := mul_nonneg ha.le (by linarith)
        have p2 : 0 ≤ c * (1 - x₂ e) := mul_nonneg hc.le (by linarith)
        have q1 : a * (1 - x₁ e) = 0 := by nlinarith
        have q2 : c * (1 - x₂ e) = 0 := by nlinarith
        have r1 := (mul_eq_zero.mp q1).resolve_left ha.ne'
        have r2 := (mul_eq_zero.mp q2).resolve_left hc.ne'
        exact ⟨by linarith, by linarith⟩
    exact funext fun e => (pt e).1
  · rintro _ ⟨I, hI, rfl⟩
    refine ⟨subset_convexHull ℝ _ ⟨I, hI, rfl⟩, fun e => ?_⟩
    unfold indicatorVec
    split_ifs <;> simp

lemma relax_inter {F₁ F₂ : Finset (Finset N)} {P₁ P₂ : Set (N → ℝ)}
    (h₁ : IsRelaxation F₁ P₁) (h₂ : IsRelaxation F₂ P₂) :
    IsRelaxation (F₁ ∩ F₂) (P₁ ∩ P₂) := by
  refine ⟨fun y hy => h₁.1 hy.1, ?_⟩
  have k1 := h₁.2
  have k2 := h₂.2
  rw [convexHull_inter_bin] at k1 k2 ⊢
  rw [Finset.coe_inter, Set.image_inter indicatorVec_injective, ← k1, ← k2]
  ext y
  simp only [Set.mem_inter_iff]
  tauto

lemma downClosed_inter {F₁ F₂ : Finset (Finset N)} (h₁ : DownClosed F₁) (h₂ : DownClosed F₂) :
    DownClosed (F₁ ∩ F₂) := by
  intro I hI J hJ
  rw [Finset.mem_inter] at hI ⊢
  exact ⟨h₁ I hI.1 J hJ, h₂ I hI.2 J hJ⟩

end MaxA3bCombine

open OnlineCRS.Combine

/-- **The combination lives on a feasible setting: `P₁ ∩ P₂` is a relaxation of `F₁ ∩ F₂`.**
Feldman, Svensson, Zenklusen, *Online Contention Resolution Schemes*, arXiv:1508.00142v2, Definition 2.10, p. 15 (unnumbered claim): "Given two greedy OCRSs `π¹` and `π²` for polytopes
`P₁` and `P₂`, the combination of `π¹` and `π²` is a greedy OCRS `π` for the polytope
`P = P₁ ∩ P₂`. For every input `x ∈ P`, `π` is defined by the down-closed family
`F_{π,x} = F_{π¹,x} ∩ F_{π²,x}`."

If `F₁, F₂` are down-closed and `P₁, P₂` are relaxations of `P_{F₁}, P_{F₂}`, then `F₁ ∩ F₂` is
down-closed and `P₁ ∩ P₂` is a relaxation of `P_{F₁ ∩ F₂}` (Definition 1.3's setting for the
combination).

**Formalization Note.** Reading 4: `P₁, P₂` are arbitrary subsets of `[0,1]^N` satisfying
Definition 1.1's `{0,1}`-point condition, not necessarily polytopes. -/
theorem solution {N : Type*} [Fintype N] [DecidableEq N]
    {F₁ F₂ : Finset (Finset N)} {P₁ P₂ : Set (N → ℝ)}
    (hF₁ : DownClosed F₁) (hF₂ : DownClosed F₂)
    (hP₁ : IsRelaxation F₁ P₁) (hP₂ : IsRelaxation F₂ P₂) :
    DownClosed (F₁ ∩ F₂) ∧ IsRelaxation (F₁ ∩ F₂) (P₁ ∩ P₂) := by
  exact ⟨MaxA3bCombine.downClosed_inter hF₁ hF₂, MaxA3bCombine.relax_inter hP₁ hP₂⟩

