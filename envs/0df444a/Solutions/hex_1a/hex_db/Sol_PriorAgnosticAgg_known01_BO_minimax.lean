-- Prove2me | solution 1 for PriorAgnosticAgg.known01_BO_minimax
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:22.638764+00:00
-- url     : https://prove2.me/submissions/cc4e5d4f-5832-4eb6-b1ef-5b1756f70983

import Mathlib
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Theorems.hex_36.hex_e5.Thm_PriorAgnosticAgg_known01_CI_BO_lower_bound
import Theorems.hex_e5.hex_82.Thm_PriorAgnosticAgg_RegBO_fPre_le

universe u
namespace PriorAgnosticAgg
open MeasureTheory

theorem known01_BO_minimax :
    (∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)) ∧
      Reg.{u} fPre (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) ∧
      Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) := by
  have up : ∀ P : Instance.{u} → Prop, (∀ I, P I → I.IsBlackwellOrdered) →
      Reg.{u} fPre P ≤ (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) := by
    intro P hP
    refine le_trans ?_ RegBO_fPre_le.{u}
    unfold RegBO Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u})
      (_ : J.IsBlackwellOrdered) => ((regret fPre J : ℝ) : EReal)) I (hP I hI)
  have low : ∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
    intro f
    refine le_trans (known01_CI_BO_lower_bound.{u} f) ?_
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u})
      (_ : J.IsBlackwellOrdered ∧ J.θ₁ = 0 ∧ J.θ₂ = 1) => ((regret f J : ℝ) : EReal)) I hI.2
  exact ⟨low, le_antisymm (up _ fun I h => h.1) (low fPre),
    le_antisymm (up _ fun I h => h.2.1) (known01_CI_BO_lower_bound.{u} fPre)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)) ∧
      Reg.{u} fPre (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) ∧
      Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) :=
  PriorAgnosticAgg.known01_BO_minimax
