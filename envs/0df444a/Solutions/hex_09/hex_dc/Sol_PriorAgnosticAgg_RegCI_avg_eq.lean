-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_avg_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:50:16.353487+00:00
-- url     : https://prove2.me/submissions/dce52f3a-b5c2-49dd-8bee-64bbae6c371f

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_2f.hex_e4.Thm_PriorAgnosticAgg_binRegret_avg_le
import Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le
import Theorems.hex_44.hex_5f.Thm_PriorAgnosticAgg_binRegret_simple_avg_instance
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg

open MeasureTheory

namespace AvgReg

lemma avg_isAggFn : IsAggFn (fun x₁ x₂ : ℝ => (x₁ + x₂) / 2) := by
  intro x₁ hx₁ x₂ hx₂
  obtain ⟨h1, h2⟩ := hx₁; obtain ⟨h3, h4⟩ := hx₂
  constructor <;> linarith

lemma avg_measurable : Measurable (Function.uncurry (fun x₁ x₂ : ℝ => (x₁ + x₂) / 2)) :=
  (measurable_fst.add measurable_snd).div_const 2

lemma Reg_avg_le (P : Instance.{u} → Prop) (hP : ∀ I, P I → I.IsCI) :
    Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) P ≤ ((1 / 16 : ℝ) : EReal) := by
  refine iSup₂_le fun I hI => EReal.coe_le_coe_iff.2 ?_
  have hθ := I.hθ
  have h1 : (I.θ₂ - I.θ₁) ^ 2 / 16 ≤ 1 / 16 := by
    have h0 : 0 ≤ I.θ₂ - I.θ₁ := by linarith [hθ.2.1]
    have h1 : I.θ₂ - I.θ₁ ≤ 1 := by linarith [hθ.1, hθ.2.2]
    have : (I.θ₂ - I.θ₁) ^ 2 ≤ 1 := by nlinarith
    linarith
  refine le_trans (ci_regret_le_of_binRegret_le _ avg_isAggFn avg_measurable I (hP I hI) _ ?_) h1
  intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
  exact binRegret_avg_le _ _ _ _ _ _ _ ⟨measureReal_nonneg, measureReal_le_one⟩ hu₁ hv₁ hu₂ hv₂

lemma Reg_avg_ge (P : Instance.{u} → Prop)
    (hP : ∀ I : Instance.{u}, (I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals) → P I) :
    ((1 / 16 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) P := by
  have h := binRegret_le_Reg_two.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) 0 1
    ⟨le_refl _, zero_le_one, le_refl _⟩ (1 / 2) 0 1 (1 / 2) (1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨le_refl _, zero_le_one⟩ ⟨zero_le_one, le_refl _⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  rw [binRegret_simple_avg_instance] at h
  refine le_trans h ?_
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : P J) =>
    ((regret (fun x₁ x₂ => (x₁ + x₂) / 2) J : ℝ) : EReal)) I (hP I hI)

end AvgReg

/-- **Simple averaging has worst-case regret exactly `1/16`** (arXiv:2604.24517v2, Tables 2 and 4),
both with an unknown state space and with the known state space `{0,1}`. -/
theorem RegCI_avg_eq :
    RegCI.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) = ((1 / 16 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 16 : ℝ) : EReal) :=
  ⟨le_antisymm (AvgReg.Reg_avg_le _ fun _ h => h) (AvgReg.Reg_avg_ge _ fun _ h => h.1),
   le_antisymm (AvgReg.Reg_avg_le _ fun _ h => h.1)
     (AvgReg.Reg_avg_ge _ fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegCI.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) = ((1 / 16 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 16 : ℝ) : EReal) :=
  PriorAgnosticAgg.RegCI_avg_eq
