-- Prove2me | Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity
-- name    : Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:42:28.395126+00:00
-- url     : https://prove2.me/theorems/643dbafa-a2e9-5c28-9efd-ccba800bfe7f
-- title:
--   Removable Log Growth Singularity
-- statement:
--   Definitions and structural lemmas for Removable Log Growth Singularity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularity.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct ContDiff Classical
namespace GlobalTheory.CompanionTheory.ThetaBox
section Schwartz
variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
theorem decay_comp (f : SchwartzMap A ℂ) (p : E →L[ℝ] A) (k n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖p x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => f (p y)) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' k n
  refine ⟨C * ‖p‖ ^ n, fun x => ?_⟩
  have e := p.iteratedFDeriv_comp_right f.smooth' x (i := n) (by exact_mod_cast le_top)
  have h1 : ‖iteratedFDeriv ℝ n (fun y => f (p y)) x‖ ≤ ‖iteratedFDeriv ℝ n f.toFun (p x)‖ * ‖p‖ ^ n := by
    rw [show (fun y => f (p y)) = f.toFun ∘ ⇑p from rfl, e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖p x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => f (p y)) x‖
        ≤ ‖p x‖ ^ k * (‖iteratedFDeriv ℝ n f.toFun (p x)‖ * ‖p‖ ^ n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (‖p x‖ ^ k * ‖iteratedFDeriv ℝ n f.toFun (p x)‖) * ‖p‖ ^ n := by ring
    _ ≤ C * ‖p‖ ^ n := mul_le_mul_of_nonneg_right (hC (p x)) (by positivity)
def schwartzBox (f : SchwartzMap A ℂ) (g : SchwartzMap B ℂ) (p : E →L[ℝ] A) (q : E →L[ℝ] B)
    (h : ∀ x, ‖x‖ ≤ max ‖p x‖ ‖q x‖) : SchwartzMap E ℂ where
  toFun x := f (p x) * g (q x)
  smooth' := (f.smooth'.comp p.contDiff).mul (g.smooth'.comp q.contDiff)
  decay' k n := by
    choose C hC using decay_comp f p
    choose D hD using decay_comp g q
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C k i * D 0 (n - i) + C 0 i * D k (n - i)), fun x => ?_⟩
    have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (f := fun y => f (p y)) (g := fun y => g (q y))
      (f.smooth'.comp p.contDiff) (g.smooth'.comp q.contDiff) x (n := n) (by exact_mod_cast le_top)
    have h2 : ‖x‖ ^ k ≤ ‖p x‖ ^ k + ‖q x‖ ^ k := by
      rcases le_max_iff.1 (h x) with h' | h'
      · exact (pow_le_pow_left₀ (norm_nonneg _) h' k).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_left₀ (norm_nonneg _) h' k).trans (le_add_of_nonneg_left (by positivity))
    refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have a1 := hC k i x
    have a2 := hC 0 i x
    have b1 := hD k (n - i) x
    have b2 := hD 0 (n - i) x
    set u := ‖iteratedFDeriv ℝ i (fun y => f (p y)) x‖
    set v := ‖iteratedFDeriv ℝ (n - i) (fun y => g (q y)) x‖
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    rw [pow_zero, one_mul] at a2 b2
    calc _ = (n.choose i : ℝ) * ((‖p x‖ ^ k * u) * v + u * (‖q x‖ ^ k * v)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul a1 b2 hv (le_trans (by positivity) a1)
        · exact mul_le_mul a2 b1 (by positivity) (hu.trans a2)
end Schwartz
variable (F : Type) [Field F] [NumberField F]
end GlobalTheory.CompanionTheory.ThetaBox
end


