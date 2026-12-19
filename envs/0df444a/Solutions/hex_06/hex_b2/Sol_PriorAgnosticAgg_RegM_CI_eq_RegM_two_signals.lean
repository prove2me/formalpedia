-- Prove2me | solution 1 for PriorAgnosticAgg.RegM_CI_eq_RegM_two_signals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:33:58.670485+00:00
-- url     : https://prove2.me/submissions/d602df7a-22e5-4aad-aaca-6277b64b19c1

import Mathlib
import Theorems.hex_ad.hex_dd.Thm_PriorAgnosticAgg_RegM_CI_eq_iSup_binRegret
import Theorems.hex_98.hex_6b.Thm_PriorAgnosticAgg_binRegret_le_RegM_mean

universe u
namespace PriorAgnosticAgg
open MeasureTheory

theorem RegM_CI_eq_RegM_two_signals (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ μ ∈ Set.Icc (0:ℝ) 1, IsAggFn (F μ)) (hFm : ∀ μ, Measurable (Function.uncurry (F μ))) :
    RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁)) Instance.IsCI
      = RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.TwoSignals) := by
  set g : MarginalAgg := fun P₁ _ => F (∫ x, x ∂P₁) with hg
  apply le_antisymm
  · conv_lhs => unfold RegM
    refine iSup₂_le fun I hI => ?_
    have h1 : ((regretM g I : ℝ) : EReal) ≤ RegM.{u} g (fun J => J.IsCI ∧ J.θ₁ = I.θ₁ ∧ J.θ₂ = I.θ₂) :=
      le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI ∧ J.θ₁ = I.θ₁ ∧ J.θ₂ = I.θ₂) =>
        ((regretM g J : ℝ) : EReal)) I ⟨hI, rfl, rfl⟩
    refine h1.trans ?_
    rw [hg, RegM_CI_eq_iSup_binRegret.{u} F hF hFm I.θ₁ I.θ₂ I.hθ]
    refine iSup₂_le fun lam hl => iSup₂_le fun u₁ hu₁ => iSup₂_le fun v₁ hv₁ =>
      iSup₂_le fun u₂ hu₂ => iSup₂_le fun v₂ hv₂ => ?_
    refine (binRegret_le_RegM_mean.{u} F I.θ₁ I.θ₂ I.hθ lam u₁ v₁ u₂ v₂ hl hu₁ hv₁ hu₂ hv₂).trans ?_
    unfold RegM
    exact iSup₂_le fun J hJ => le_iSup₂ (f := fun (K : Instance.{u}) (_ : K.IsCI ∧ K.TwoSignals) =>
      ((regretM (fun P₁ _ => F (∫ x, x ∂P₁)) K : ℝ) : EReal)) J ⟨hJ.1, hJ.2.2.2⟩
  · unfold RegM
    exact iSup₂_le fun J hJ => le_iSup₂ (f := fun (K : Instance.{u}) (_ : K.IsCI) =>
      ((regretM g K : ℝ) : EReal)) J hJ.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ μ ∈ Set.Icc (0:ℝ) 1, IsAggFn (F μ)) (hFm : ∀ μ, Measurable (Function.uncurry (F μ))) :
    RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁)) Instance.IsCI
      = RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.TwoSignals) :=
  PriorAgnosticAgg.RegM_CI_eq_RegM_two_signals F hF hFm
