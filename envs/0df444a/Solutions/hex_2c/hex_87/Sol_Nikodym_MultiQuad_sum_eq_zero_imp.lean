-- Prove2me | solution 1 for Nikodym.MultiQuad.sum_eq_zero_imp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:17:45.992399+00:00
-- url     : https://prove2.me/submissions/19d19a89-69f2-436e-bda4-96335fe62a20

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono
import Theorems.hex_f0.hex_75.Thm_Nikodym_MultiQuad_sqrtProd_insert
import Theorems.hex_f9.hex_f1.Thm_Nikodym_MultiQuad_inv_mem_radSpan
import Theorems.hex_ac.hex_25.Thm_Nikodym_MultiQuad_sqrt_notMem_radSpan

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution (s : Finset ℕ) : Admissible s → ∀ c : Finset ℕ → ℚ,
    ∑ T ∈ s.powerset, (c T : ℝ) * sqrtProd T = 0 → ∀ T ∈ s.powerset, c T = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ c hc T hT
    rw [powerset_empty, mem_singleton] at hT
    subst hT
    rw [powerset_empty, sum_singleton, sqrtProd_empty, mul_one] at hc
    exact_mod_cast hc
  | insert p t hp ih =>
    intro hadm c hc
    have hadm' : Admissible t := hadm.mono (subset_insert p t)
    have hp1 : 1 < p := hadm.one_lt p (mem_insert_self p t)
    have hpsq : Squarefree p := hadm.squarefree p (mem_insert_self p t)
    have hpcop : ∀ a ∈ t, Nat.Coprime p a := fun a ha ↦
      hadm.coprime p (mem_insert_self p t) a (mem_insert_of_mem ha) (fun h ↦ hp (h ▸ ha))
    have ihp : Real.sqrt p ∉ radSpan t := sqrt_notMem_radSpan t hadm' p hp1 hpsq hpcop
    -- split the relation as `A + B √p = 0`
    have hdisj : Disjoint t.powerset (t.powerset.image (insert p)) := by
      rw [disjoint_left]
      intro T hT hT'
      obtain ⟨U, -, rfl⟩ := mem_image.1 hT'
      exact hp (mem_powerset.1 hT (mem_insert_self p U))
    have hinj : ∀ U ∈ t.powerset, ∀ V ∈ t.powerset, insert p U = insert p V → U = V := by
      intro U hU V hV hUV
      have hU' : p ∉ U := fun h ↦ hp (mem_powerset.1 hU h)
      have hV' : p ∉ V := fun h ↦ hp (mem_powerset.1 hV h)
      rw [← erase_insert hU', hUV, erase_insert hV']
    rw [powerset_insert, sum_union hdisj, sum_image hinj] at hc
    set A : ℝ := ∑ T ∈ t.powerset, (c T : ℝ) * sqrtProd T with hA
    set B : ℝ := ∑ T ∈ t.powerset, (c (insert p T) : ℝ) * sqrtProd T with hB
    have hAmem : A ∈ radSpan t := Submodule.sum_mem _ fun T hT ↦
      ratCast_mul_mem_radSpan _ (sqrtProd_mem_radSpan (mem_powerset.1 hT))
    have hBmem : B ∈ radSpan t := Submodule.sum_mem _ fun T hT ↦
      ratCast_mul_mem_radSpan _ (sqrtProd_mem_radSpan (mem_powerset.1 hT))
    have hrel : A + B * Real.sqrt p = 0 := by
      rw [← hc, hA, hB, sum_mul]
      congr 1
      refine sum_congr rfl fun T hT ↦ ?_
      have hpT : p ∉ T := fun h ↦ hp (mem_powerset.1 hT h)
      rw [sqrtProd_insert hpT]
      ring
    have hB0 : B = 0 := by
      by_contra hB0
      refine ihp ?_
      have : Real.sqrt p = -(B⁻¹ * A) := by
        field_simp
        linear_combination hrel
      rw [this]
      exact (radSpan t).neg_mem (mul_mem_radSpan (inv_mem_radSpan hBmem) hAmem)
    have hA0 : A = 0 := by simpa [hB0] using hrel
    have h1 := ih hadm' c hA0
    have h2 := ih hadm' (fun T ↦ c (insert p T)) hB0
    intro T hT
    rw [powerset_insert, mem_union] at hT
    rcases hT with hT | hT
    · exact h1 T hT
    · obtain ⟨U, hU, rfl⟩ := mem_image.1 hT
      exact h2 U hU
end Nikodym.MultiQuad
