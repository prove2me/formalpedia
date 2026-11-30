-- Prove2me | Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
-- name    : SLT_GaussianPoincare_TaylorBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:01:33.597787+00:00
-- url     : https://prove2.me/theorems/91399049-867b-521b-b884-324b0582a9b6
-- title:
--   Taylor Bound
-- statement:
--   Definitions and structural lemmas for Taylor Bound, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
namespace TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
lemma deriv2_continuous {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Continuous (deriv (deriv f)) := by
  have h2 : ContDiff ℝ 2 f := hf.1
  have hc0 : ContDiff ℝ 0 (deriv^[2] f) := h2.iterate_deriv' 0 2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply] at hc0
  exact hc0.continuous
lemma deriv2_hasCompactSupport {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    HasCompactSupport (deriv (deriv f)) := by
  have hsupp := hf.2
  apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
  intro x hx
  by_contra h
  have hout : x ∉ tsupport f := h
  -- x is in the complement of the closed set tsupport f
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hmem : (tsupport f)ᶜ ∈ 𝓝 x := hopen.mem_nhds hout
  -- On the complement, f = 0 because tsupport f ⊇ support f
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hmem] with y hy
    simp only [Pi.zero_apply]
    have hnotsupp : y ∉ tsupport f := hy
    rw [tsupport] at hnotsupp
    simp only [mem_closure_iff_nhds, not_forall, not_nonempty_iff_eq_empty] at hnotsupp
    obtain ⟨U, hUmem, hUempty⟩ := hnotsupp
    have hy_in_U : y ∈ U := mem_of_mem_nhds hUmem
    have hynot : y ∉ support f := by
      intro hyin
      have : y ∈ U ∩ support f := ⟨hy_in_U, hyin⟩
      rw [hUempty] at this
      exact this
    exact notMem_support.mp hynot
  have hderiv1 : deriv f =ᶠ[𝓝 x] 0 := by
    have h1 := hzero.deriv
    have hzero_eq : (0 : ℝ → ℝ) = fun _ => 0 := rfl
    rw [hzero_eq] at h1
    simp only [deriv_const'] at h1
    exact h1
  have hderiv2 : deriv (deriv f) =ᶠ[𝓝 x] 0 := by
    have h2 := hderiv1.deriv
    have hzero_eq : (0 : ℝ → ℝ) = fun _ => 0 := rfl
    rw [hzero_eq] at h2
    simp only [deriv_const'] at h2
    exact h2
  have heq : deriv (deriv f) x = 0 := hderiv2.self_of_nhds
  rw [mem_support] at hx
  exact hx heq
theorem deriv2_bounded_of_compactlySupported {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |deriv (deriv f) x| ≤ K := by
  have hcont : Continuous (deriv (deriv f)) := deriv2_continuous hf
  have hsupp : HasCompactSupport (deriv (deriv f)) := deriv2_hasCompactSupport hf
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  use max 0 C
  constructor
  · exact le_max_left 0 C
  · intro x
    calc |deriv (deriv f) x| = ‖deriv (deriv f) x‖ := (Real.norm_eq_abs _).symm
      _ ≤ C := hC x
      _ ≤ max 0 C := le_max_right 0 C
def secondDerivBound (f : ℝ → ℝ) (hf : CompactlySupportedSmooth f) : ℝ :=
  (deriv2_bounded_of_compactlySupported hf).choose
lemma deriv_continuous_of_compactlySupported {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Continuous (deriv f) := by
  have : ContDiff ℝ 1 (deriv f) := hf.1.iterate_deriv' 1 1
  exact this.continuous
lemma deriv_hasCompactSupport {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    HasCompactSupport (deriv f) := by
  apply HasCompactSupport.of_support_subset_isCompact hf.2.isCompact
  intro x hx
  by_contra h
  have hout : x ∉ tsupport f := h
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hmem : (tsupport f)ᶜ ∈ 𝓝 x := hopen.mem_nhds hout
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hmem] with y hy
    simp only [Pi.zero_apply]
    have hnotsupp : y ∉ tsupport f := hy
    rw [tsupport] at hnotsupp
    simp only [mem_closure_iff_nhds, not_forall, not_nonempty_iff_eq_empty] at hnotsupp
    obtain ⟨U, hUmem, hUempty⟩ := hnotsupp
    have hy_in_U : y ∈ U := mem_of_mem_nhds hUmem
    have hynot : y ∉ support f := by
      intro hyin
      have : y ∈ U ∩ support f := ⟨hy_in_U, hyin⟩
      rw [hUempty] at this
      exact this
    exact notMem_support.mp hynot
  have hderiv1 : deriv f =ᶠ[𝓝 x] 0 := by
    have h1 := hzero.deriv
    have hzero_eq : (0 : ℝ → ℝ) = fun _ => 0 := rfl
    rw [hzero_eq] at h1
    simp only [deriv_const'] at h1
    exact h1
  have heq : deriv f x = 0 := hderiv1.self_of_nhds
  rw [mem_support] at hx
  exact hx heq
theorem deriv_bounded_of_compactlySupported {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv f x| ≤ C := by
  have hcont := deriv_continuous_of_compactlySupported hf
  have hsupp := deriv_hasCompactSupport hf
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  use max 0 C, le_max_left 0 C
  intro x
  calc |deriv f x| = ‖deriv f x‖ := (Real.norm_eq_abs _).symm
    _ ≤ C := hC x
    _ ≤ max 0 C := le_max_right 0 C
def firstDerivBound (f : ℝ → ℝ) (hf : CompactlySupportedSmooth f) : ℝ :=
  (deriv_bounded_of_compactlySupported hf).choose
end TaylorBound
end


