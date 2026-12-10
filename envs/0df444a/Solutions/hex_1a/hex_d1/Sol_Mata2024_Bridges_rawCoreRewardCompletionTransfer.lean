-- Prove2me | solution 1 for Mata2024.Bridges.rawCoreRewardCompletionTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:43:34.288304+00:00
-- url     : https://prove2.me/submissions/cb6f1d18-0a7a-4e8b-803e-b67466445986

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ed.hex_e5.Thm_Noba2021_Bridges_measurableIntegralCompletion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false


private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0→Ω→ℝ) (hX : ∀ t,Measurable (X t))
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P.completion F)
    (hL : ∀ᵐ ω ∂P.completion, ∀ t,L.X t ω=X t ω)
    (b q x : ℝ) (f : ℝ→ℝ) (dual : Bool) (G : ℝ×(ℝ≥0→ℝ)→ℝ) (hmG : Measurable G)
    (hG : ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0) :
    let V (t : ℝ≥0) (ω : Ω) := if dual then -L.X t ω else L.X t ω
    let Y (t : ℝ≥0) (ω : Ω) := b-(max (b-x) (LevyExtrema.SBA.runSup (fun s => V s ω) t)-V t ω)
    (∫ ω,G (x,fun t => if dual then -X t ω else X t ω) ∂P) =
      ∫ ω, ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<strictBelow Y 0 ω
        then Real.exp (-q*t)*f (Y t.toNNReal ω) else 0 ∂volume ∂P.completion := by
  dsimp only
  let V (t : ℝ≥0) (ω : Ω) := if dual then -L.X t ω else L.X t ω
  let Y (t : ℝ≥0) (ω : Ω) := b-(max (b-x) (LevyExtrema.SBA.runSup (fun s => V s ω) t)-V t ω)
  let A (ω : Ω) := G (x,fun t => if dual then -X t ω else X t ω)
  have hA : Measurable A := hmG.comp (measurable_const.prodMk (measurable_pi_lambda _ fun t => by
    cases dual <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact hX t
    · exact (hX t).neg))
  change (∫ ω,A ω ∂P)=_
  rw [← Noba2021.Bridges.measurableIntegralCompletion P _ hA]
  apply integral_congr_ae
  filter_upwards [hL] with ω ho
  have E : A ω=G (x,fun t => V t ω) := by
    unfold A
    simp only [V,ho]
  have hV : IsCadlag (fun t => V t ω) := by
    intro t
    by_cases ht : 0<t
    · obtain ⟨l,hl⟩ := L.leftLim ω t ht
      cases dual
      · exact ⟨L.rightCont ω t,l,hl⟩
      · exact ⟨(L.rightCont ω t).neg,-l,hl.neg⟩
    · have hEq : t=0 := le_antisymm (not_lt.mp ht) bot_le
      subst t
      have hN : 𝓝[<] (0:ℝ≥0)=⊥ := by simp
      cases dual
      · exact ⟨L.rightCont ω 0,0,by simp [hN]⟩
      · exact ⟨(L.rightCont ω 0).neg,0,by simp [hN]⟩
  have h0 : V 0 ω=0 := by cases dual <;> simp [V,L.X_zero]
  have H := hG x (fun t => V t ω) hV h0
  dsimp only at H
  rw [E,H]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  have HE : strictBelow (fun t (_ : Unit) => Y t ω) 0 ()=strictBelow Y 0 ω := rfl
  dsimp only
  have E' : strictBelow (fun t (_ : Unit) => b-(max (b-x)
      (LevyExtrema.SBA.runSup (fun s => V s ω) t)-V t ω)) 0 ()=strictBelow Y 0 ω := rfl
  rw [E']
  exact agreeIte Iff.rfl _ _
