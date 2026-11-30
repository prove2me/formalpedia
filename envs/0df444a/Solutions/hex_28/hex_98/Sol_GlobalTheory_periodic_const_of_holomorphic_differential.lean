-- Prove2me | solution 1 for GlobalTheory.periodic_const_of_holomorphic_differential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:39.685908+00:00
-- url     : https://prove2.me/submissions/bcdfedb5-d4a6-4435-a11a-218507f903e4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : V → ℝ) (K Λ : Set V)
    (hf : ContDiff ℝ 1 f)
    (hhol : ∀ a : V, Differentiable ℂ (fun z => ((fderiv ℝ f z a : ℝ) : ℂ) - Complex.I * ((fderiv ℝ f z (Complex.I • a) : ℝ) : ℂ)))
    (hK : IsCompact K) (hper : ∀ l ∈ Λ, ∀ z, f (z + l) = f z)
    (hcov : ∀ z, ∃ k ∈ K, ∃ l ∈ Λ, z = k + l) : ∀ z, f z = f 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hperd : ∀ l ∈ Λ, ∀ z, fderiv ℝ f (z + l) = fderiv ℝ f z := by
    intro l hl z
    have h1 : (fun w => f (w + l)) = f := funext fun w => hper l hl w
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := z) l
    rw [h1] at h2
    exact h2.symm
  have hperd' : ∀ z, ∃ k ∈ K, fderiv ℝ f z = fderiv ℝ f k := by
    intro z
    obtain ⟨k, hk, l, hl, rfl⟩ := hcov z
    exact ⟨k, hk, hperd l hl k⟩
  have hconst : ∀ z, fderiv ℝ f z = fderiv ℝ f 0 := by
    intro z
    ext a
    set φ : V → ℂ := fun z => ((fderiv ℝ f z a : ℝ) : ℂ) - Complex.I * ((fderiv ℝ f z (Complex.I • a) : ℝ) : ℂ) with hφ
    have hφc : Continuous φ := by
      have h1 : Continuous fun z => fderiv ℝ f z a := hcd.clm_apply continuous_const
      have h2 : Continuous fun z => fderiv ℝ f z (Complex.I • a) := hcd.clm_apply continuous_const
      exact (Complex.continuous_ofReal.comp h1).sub (continuous_const.mul (Complex.continuous_ofReal.comp h2))
    have hbd : Bornology.IsBounded (Set.range φ) := by
      refine ((hK.image hφc).isBounded).subset ?_
      rintro _ ⟨w, rfl⟩
      obtain ⟨k, hk, hkw⟩ := hperd' w
      exact ⟨k, hk, by simp only [hφ, hkw]⟩
    have hL := (hhol a).apply_eq_apply_of_bounded hbd z 0
    have := congrArg Complex.re hL
    simpa [hφ] using this
  have hne : K.Nonempty := by
    obtain ⟨k, hk, _, _, _⟩ := hcov 0
    exact ⟨k, hk⟩
  obtain ⟨z₀, -, hmax⟩ := hK.exists_isMaxOn hne hd.continuous.continuousOn
  have hglob : IsLocalMax f z₀ := by
    refine Filter.Eventually.of_forall fun z => ?_
    obtain ⟨k, hk, l, hl, rfl⟩ := hcov z
    rw [hper l hl k]
    exact hmax hk
  have h0 : ∀ z, fderiv ℝ f z = 0 := by
    intro z
    rw [hconst z, ← hconst z₀]
    exact hglob.fderiv_eq_zero
  intro z
  exact is_const_of_fderiv_eq_zero hd h0 z 0
end GlobalTheory
