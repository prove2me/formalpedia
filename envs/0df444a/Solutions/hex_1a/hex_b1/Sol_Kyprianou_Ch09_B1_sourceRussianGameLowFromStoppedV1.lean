-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameLowFromStoppedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:54:11.001962+00:00
-- url     : https://prove2.me/submissions/b24a73ad-3911-47ff-a5fa-e28e87459ed2

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_6a.hex_af.Thm_Kyprianou_Ch09_B1_sourceRussianGameCutoffExpectationV1
import Theorems.hex_27.hex_c6.Thm_Kyprianou_Ch09_B1_sourceRussianGamePairPayoffIntegrableV1
import Theorems.hex_b0.hex_7a.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowPairComparisonV1
import Theorems.hex_27.hex_15.Thm_Kyprianou_Ch09_B1_sourceRussianGameSettlementAndOrderV1
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology
open Kyprianou.Ch09.B1

/-- The exact low-penalty saddle follows from bounded-clock candidate bounds,
geometric contacts, and a common terminal envelope. Sup/inf allows
opponent times equal to infinity. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z δ : ℝ) (v : ℝ → ℝ)
    (τs σs : Ω → WithTop ℝ≥0) (hτs : AdmissibleStop F τs) (hσs : AdmissibleStop F σs)
    (hx : 0 ≤ x) (hOb : ∀ y ≥ 0, Real.exp y ≤ v y ∧ v y ≤ Real.exp y+δ)
    (hL : ∀ y ≥ z, v y = Real.exp y) (hU : v 0 = 1+δ) :
    let M := fun (t : ℝ≥0) w => max x (pathSupAt X (↑t : WithTop ℝ≥0) w)
    let Y := fun t w => M t w - X t w
    let A := fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ) + X t w)
    let G := fun t w => A t w * v (Y t w)
    let L := fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ) + M t w)
    let H := fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ)) *
      (Real.exp (M t w) + δ * Real.exp (X t w))
    (∀ᵐ w ∂P, ∀ t, 0 ≤ Y t w) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, τs w = ↑t → z ≤ Y t w) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, σs w = ↑t → Y t w = 0) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σs w → M t w = x) →
    (∃ D : Ω → ℝ, Integrable D P ∧ ∀ᵐ w ∂P,
      (∀ t, 0 ≤ L t w ∧ L t w ≤ H t w ∧ H t w ≤ D w) ∧
      Tendsto (fun t => L t w) atTop (𝓝 0) ∧ Tendsto (fun t => H t w) atTop (𝓝 0)) →
    (∀ τ σ : Ω → WithTop ℝ≥0, AdmissibleStop F τ → AdmissibleStop F σ →
      (∀ᵐ w ∂P, min (τ w) (σ w) ≠ ⊤) → Integrable (russianGameGain X q x δ τ σ) P) →
    (∀ (τ : Ω → WithTop ℝ≥0) (n : ℕ), AdmissibleStop F τ →
      (∀ w, τ w ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)) →
      let T := fun w => (τ w).untopD (0 : ℝ≥0)
      Integrable (fun w => G (T w) w) P ∧
      ((∀ᵐ w ∂P, τ w ≤ τs w) → v x ≤ ∫ w, G (T w) w ∂P) ∧
      ((∀ᵐ w ∂P, M (T w) w = x) → (∫ w, G (T w) w ∂P) ≤ v x)) →
    russianGameValue P F X q x δ = v x ∧ RussianGameSaddle P F X q x δ τs σs := by
  intro M Y A G L H hY hHit hCancel hFrozen env hPay hBounded
  obtain ⟨D,hD,hEnv⟩ := env
  have hGE (w : Ω) (t : ℝ≥0) :
      A t w * Real.exp (Y t w) = L t w := by
    unfold A Y L
    rw [← Real.exp_add]
    congr 1
    ring
  have hHE (w : Ω) (t : ℝ≥0) :
      A t w * (Real.exp (Y t w) + δ) = H t w := by
    rw [mul_add,hGE]
    unfold A L H
    rw [Real.exp_add (-q*(t:ℝ)),Real.exp_add (-q*(t:ℝ)),mul_add]
    ring
  have hControl : ∀ᵐ w ∂P, (∀ t, ‖G t w‖ ≤ D w) ∧
      Tendsto (fun t => G t w) atTop (𝓝 0) := by
    filter_upwards [hEnv,hY] with w hw hy
    have hb (t : ℝ≥0) : L t w ≤ G t w ∧ G t w ≤ H t w := by
      rw [← hGE,← hHE]
      refine ⟨mul_le_mul_of_nonneg_left (hOb _ (hy t)).1 (Real.exp_nonneg _),
        mul_le_mul_of_nonneg_left (hOb _ (hy t)).2 (Real.exp_nonneg _)⟩
    exact ⟨fun t => by rw [Real.norm_of_nonneg ((hw.1 t).1.trans (hb t).1)]
                       exact (hb t).2.trans (hw.1 t).2.2,
      tendsto_of_tendsto_of_tendsto_of_le_of_le hw.2.1 hw.2.2
        (fun t => (hb t).1) (fun t => (hb t).2)⟩
  have hPG (τ σ : Ω → WithTop ℝ≥0) (ht : AdmissibleStop F τ) (hs : AdmissibleStop F σ) :
      Integrable (russianGameGain X q x δ τ σ) P := by
    apply sourceRussianGamePairPayoffIntegrableV1 P X q x δ τ σ D hD
      (hEnv.mono (fun _ hw => ⟨hw.1,hw.2.1⟩))
    intro n
    let a := fun w => min (τ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)
    let b := fun w => min (σ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)
    have ha : IsStoppingTime F a := (show IsStoppingTime F τ from ht).min_const _
    have hb : IsStoppingTime F b := (show IsStoppingTime F σ from hs).min_const _
    exact (hPay a b ha hb (ae_of_all P (fun w =>
      ne_top_of_le_ne_top WithTop.coe_ne_top
        ((min_le_left (a w) (b w)).trans (min_le_right _ _))))).aestronglyMeasurable
  have hExt (ρ : Ω → WithTop ℝ≥0) (hρ : AdmissibleStop F ρ) :
      let C := fun w => match ρ w with | ⊤ => 0 | (t : ℝ≥0) => G t w
      let ρn := fun (n : ℕ) w => min (ρ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)
      Integrable C P ∧
      ((∀ᵐ w ∂P, ρ w ≤ τs w) → v x ≤ ∫ w, C w ∂P) ∧
      ((∀ᵐ w ∂P, ρ w ≤ σs w) → (∫ w, C w ∂P) ≤ v x) := by
    intro C ρn
    have hData (n : ℕ) := hBounded (ρn n) n
      ((show IsStoppingTime F ρ from hρ).min_const _) (fun _ => min_le_right _ _)
    obtain ⟨hCi,hCT⟩ := sourceRussianGameCutoffExpectationV1 P G ρ D hD hControl
      (fun n => (hData n).1.aestronglyMeasurable)
    refine ⟨hCi, ?_, ?_⟩
    · intro ht
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds hCT
      intro n
      exact (hData n).2.1 (ht.mono (fun w hw => (min_le_left _ _).trans hw))
    · intro hs
      apply le_of_tendsto_of_tendsto' hCT tendsto_const_nhds
      intro n
      apply (hData n).2.2
      filter_upwards [hs,hFrozen] with w hw hf
      have he : ρn n w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp he
      change M ((ρn n w).untopD 0) w = x
      rw [← ht,WithTop.untopD_coe]
      exact hf _ (ht.symm ▸ (min_le_left _ _).trans hw)
  refine sourceRussianGameSettlementAndOrderV1.1 P F X q x δ (v x) τs σs hτs hσs
    ((Real.exp_nonneg _).trans (hOb x hx).1) ?_ ?_
  · intro τ hτ
    let ρ := fun w => min (τ w) (σs w)
    have hs : AdmissibleStop F ρ := (show IsStoppingTime F τ from hτ).min hσs
    obtain ⟨hCi,_,hAbove⟩ := hExt ρ hs
    refine (integral_mono_ae (hPG τ σs hτ hσs) hCi ?_).trans
      (hAbove (ae_of_all P (fun _ => min_le_right _ _)))
    filter_upwards [hY,hCancel] with w hy ht
    exact (sourceRussianGameLowPairComparisonV1 X q x z δ v w τ σs
      (fun _ => hy _) hOb hL hU).2 ht
  · intro σ hσ
    let ρ := fun w => min (τs w) (σ w)
    have hs : AdmissibleStop F ρ := (show IsStoppingTime F τs from hτs).min hσ
    obtain ⟨hCi,hBelow,_⟩ := hExt ρ hs
    refine (hBelow (ae_of_all P (fun _ => min_le_left _ _))).trans
      (integral_mono_ae hCi (hPG τs σ hτs hσ) ?_)
    filter_upwards [hY,hHit] with w hy ht
    exact (sourceRussianGameLowPairComparisonV1 X q x z δ v w τs σ
      (fun _ => hy _) hOb hL hU).1 ht
