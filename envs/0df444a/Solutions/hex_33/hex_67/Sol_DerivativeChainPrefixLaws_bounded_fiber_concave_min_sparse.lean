-- Prove2me | solution 1 for DerivativeChainPrefixLaws.bounded_fiber_concave_min_sparse
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:47:31.576121+00:00
-- url     : https://prove2.me/submissions/237a89f4-bad5-45c2-972c-1817e888390e

import Mathlib
import Theorems.hex_3a.hex_5f.Thm_DerivativeChainPrefixLaws_extreme_nonnegative_fiber_support
import Theorems.hex_84.hex_8a.Thm_DerivativeChainPrefixLaws_nonnegative_linear_fiber_isCompact_of_bound
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem compact_concave_min_extreme {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (hS : IsCompact S) (hne : S.Nonempty)
    (f : E → ℝ) (hcont : Continuous f) (hconc : ConcaveOn ℝ S f) :
    ∃ p ∈ Set.extremePoints ℝ S,∀ q ∈ S,f p ≤ f q := by
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  let T : Set E := {q ∈ S | f q=f p}
  have hT : IsCompact T := hS.inter_right (isClosed_eq hcont continuous_const)
  have hTe : IsExtreme ℝ S T := by
    refine ⟨fun _ h => h.1,?_⟩
    intro x hx y hy z hz hseg
    obtain ⟨a,b,ha,hb,hab,heq⟩ := hseg
    have H := hconc.2 hx hy ha.le hb.le hab
    rw [heq,hz.2] at H
    have hxlow : f p ≤ f x := hmin hx
    have hylow : f p ≤ f y := hmin hy
    have hnonneg := mul_nonneg hb.le (sub_nonneg.mpr hylow)
    have hmass : a*f p+b*f p=f p := by nlinarith [congrArg (fun t : ℝ => t*f p) hab]
    have hval : f x=f p := by
      simp only [smul_eq_mul] at H
      have hscaled : a*f x ≤ a*f p := by nlinarith
      exact le_antisymm ((mul_le_mul_iff_of_pos_left ha).mp hscaled) hxlow
    exact ⟨hx,hval⟩
  obtain ⟨q,hq⟩ := hT.extremePoints_nonempty ⟨p,hp,rfl⟩
  refine ⟨q,hTe.extremePoints_subset_extremePoints hq,?_⟩
  intro x hx
  rw [hq.1.2]
  exact hmin hx



end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPrefixLaws




theorem solution {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (B p0 : ι → ℝ)
    (h0 : (∀ i,0 ≤ p0 i) ∧ A p0=b)
    (hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A w=b → ∀ i,w i ≤ B i)
    (f : (ι → ℝ) → ℝ) (hcont : Continuous f)
    (hconc : ConcaveOn ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b} f) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ A p=b ∧
      Fintype.card {i : ι // p i ≠ 0} ≤ Module.finrank ℝ F ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → f p ≤ f q := by
  obtain ⟨p,hp,hmin⟩ := _root_.DerivativeChainPrefixLaws.compact_concave_min_extreme
    {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b}
    (_root_.DerivativeChainPrefixLaws.nonnegative_linear_fiber_isCompact_of_bound A b B hbound) ⟨p0,h0⟩ f hcont hconc
  exact ⟨p,hp.1.1,hp.1.2,_root_.DerivativeChainPrefixLaws.extreme_nonnegative_fiber_support A b p hp,
    fun q hq hAq => hmin q ⟨hq,hAq⟩⟩
