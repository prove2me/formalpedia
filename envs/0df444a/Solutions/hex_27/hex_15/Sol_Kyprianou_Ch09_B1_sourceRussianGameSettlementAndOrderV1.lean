-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameSettlementAndOrderV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:25:03.95707+00:00
-- url     : https://prove2.me/submissions/1301eaeb-cc90-43d6-a5fc-e2eb2ecb24b2

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

private theorem gameOrderSqueeze {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x δ v : ℝ) (τs σs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleStop F τs) (hσs : AdmissibleStop F σs) (hv : 0 ≤ v)
    (hU : ∀ τ, AdmissibleStop F τ → ∫ w, russianGameGain X q x δ τ σs w ∂P ≤ v)
    (hL : ∀ σ, AdmissibleStop F σ → v ≤ ∫ w, russianGameGain X q x δ τs σ w ∂P) :
    russianGameValue P F X q x δ = v ∧ RussianGameSaddle P F X q x δ τs σs := by
  let B := fun τ : Ω → WithTop ℝ≥0 =>
    {b : ℝ | ∃ σ : Ω → WithTop ℝ≥0, AdmissibleStop F σ ∧
      b = ∫ w, russianGameGain X q x δ τ σ w ∂P}
  let A := {a : ℝ | ∃ τ : Ω → WithTop ℝ≥0, AdmissibleStop F τ ∧ a = sInf (B τ)}
  have hMem (τ : Ω → WithTop ℝ≥0) :
      (∫ w, russianGameGain X q x δ τ σs w ∂P) ∈ B τ := ⟨σs,hσs,rfl⟩
  have hA : sInf (B τs) ∈ A := ⟨τs,hτs,rfl⟩
  have hAbove : ∀ a ∈ A, a ≤ v := by
    rintro _ ⟨τ,hτ,rfl⟩
    by_cases hb : BddBelow (B τ)
    · exact (csInf_le hb (hMem τ)).trans (hU τ hτ)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact hv
  have hBelow : v ≤ sInf (B τs) := by
    refine le_csInf ⟨_,hMem τs⟩ ?_
    rintro _ ⟨σ,hσ,rfl⟩
    exact hL σ hσ
  have he := le_antisymm (hU τs hτs) (hL σs hσs)
  refine ⟨?_,hτs,hσs,?_,?_⟩
  · change sSup A = v
    exact le_antisymm (csSup_le ⟨_,hA⟩ hAbove) (hBelow.trans (le_csSup ⟨v,hAbove⟩ hA))
  · rw [he]
    exact hU
  · rw [he]
    exact hL

private theorem settledPayoff {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (q x δ : ℝ) (hδ : 0 ≤ δ) (τ σ : Ω → WithTop ℝ≥0)
    (hτ : AdmissibleStop F τ) (hσ : AdmissibleStop F σ) :
    let ρ := fun w => min (τ w) (σ w)
    let T := fun w => (ρ w).untopD (0 : ℝ≥0)
    let M := fun w => max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)
    let Y := fun w => M w - X (T w) w
    let A := fun w => Real.exp (-q * (T w : ℝ) + X (T w) w)
    (∀ᵐ w ∂P, ρ w ≠ ⊤) →
    Measurable (fun w => X (T w) w) →
    (∀ᵐ w ∂P, 0 ≤ Y w) →
    Integrable (russianGain X q x ρ) P →
    Integrable (russianGameGain X q x δ τ σ) P ∧
      ∀ᵐ w ∂P, russianGameGain X q x δ τ σ w =
        A w * (Real.exp (Y w) + if τ w ≤ σ w then 0 else δ) := by
  intro ρ T M Y A hfin hXm hY hR
  have ht (w : Ω) (hw : ρ w ≠ ⊤) : ρ w = (T w : WithTop ℝ≥0) := by
    change ρ w = (↑((ρ w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
    lift ρ w to ℝ≥0 using hw with n
    rfl
  have hG : ∀ᵐ w ∂P, russianGain X q x ρ w = A w * Real.exp (Y w) := by
    filter_upwards [hfin] with w hw
    unfold russianGain
    rw [ht w hw]
    dsimp [A,Y,M]
    rw [← Real.exp_add]
    congr 1
    ring
  let B := fun w => if τ w ≤ σ w then 0 else δ
  have hGame : ∀ᵐ w ∂P, russianGameGain X q x δ τ σ w =
      A w * (Real.exp (Y w) + B w) := by
    filter_upwards [hfin,hG] with w hw hwG
    unfold russianGameGain
    by_cases hc : τ w ≤ σ w
    · rw [if_pos hc]
      have hρ : ρ w = τ w := min_eq_left hc
      have hh : russianGain X q x ρ w = russianGain X q x τ w := by
        unfold russianGain
        rw [hρ]
      rw [← hh, show B w = 0 from if_pos hc, add_zero]
      exact hwG
    · rw [if_neg hc]
      have hρ : ρ w = σ w := min_eq_right (le_of_not_ge hc)
      rw [← hρ, ht w hw, show B w = δ from if_neg hc]
      change Real.exp (-q * (T w : ℝ)) * (Real.exp (M w) + δ * Real.exp (X (T w) w)) =
        A w * (Real.exp (Y w) + δ)
      have hh : A w * Real.exp (Y w) = Real.exp (-q * (T w : ℝ)) * Real.exp (M w) := by
        unfold A Y
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have ha : A w = Real.exp (-q * (T w : ℝ)) * Real.exp (X (T w) w) := Real.exp_add _ _
      rw [mul_add, mul_add, hh, ha]
      ring
  have hT : Measurable T := by
    have hρstop : IsStoppingTime F ρ :=
      (show IsStoppingTime F τ from hτ).min (show IsStoppingTime F σ from hσ)
    exact (hρstop.measurable.mono hρstop.measurableSpace_le le_rfl).untopD _
  have hAm : Measurable A :=
    Real.continuous_exp.measurable.comp ((hT.coe_nnreal_real.const_mul _).add hXm)
  have hBm : Measurable B := by
    have ht' : IsStoppingTime F τ := hτ
    have hs' : IsStoppingTime F σ := hσ
    exact Measurable.ite (measurableSet_le (ht'.measurable.mono ht'.measurableSpace_le le_rfl)
      (hs'.measurable.mono hs'.measurableSpace_le le_rfl)) measurable_const measurable_const
  have hI : Integrable (fun w => A w * B w) P := by
    apply Integrable.mono' (hR.const_mul δ) (hAm.mul hBm).aestronglyMeasurable
    filter_upwards [hG,hY] with w hw hy
    have hA : 0 ≤ A w := Real.exp_nonneg _
    have hB : 0 ≤ B w := by dsimp [B]; split <;> positivity
    have hBd : B w ≤ δ := by dsimp [B]; split <;> simp_all
    change ‖A w * B w‖ ≤ δ * russianGain X q x ρ w
    rw [Real.norm_of_nonneg (mul_nonneg hA hB), hw]
    exact (mul_le_mul_of_nonneg_left hBd hA).trans
      (by
        rw [mul_comm (A w) δ, ← mul_assoc]
        exact le_mul_of_one_le_right (mul_nonneg hδ hA) (Real.one_le_exp_iff.mpr hy))
  refine ⟨(hR.add hI).congr ?_, hGame⟩
  filter_upwards [hG,hGame] with w hw hg
  change russianGain X q x ρ w + A w * B w = russianGameGain X q x δ τ σ w
  rw [hw,hg,mul_add]

theorem solution :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x δ v : ℝ) (τs σs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleStop F τs) (hσs : AdmissibleStop F σs) (hv : 0 ≤ v)
    (hU : ∀ τ, AdmissibleStop F τ → ∫ w, russianGameGain X q x δ τ σs w ∂P ≤ v)
    (hL : ∀ σ, AdmissibleStop F σ → v ≤ ∫ w, russianGameGain X q x δ τs σ w ∂P),
    russianGameValue P F X q x δ = v ∧ RussianGameSaddle P F X q x δ τs σs) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (q x δ : ℝ) (hδ : 0 ≤ δ) (τ σ : Ω → WithTop ℝ≥0)
    (hτ : AdmissibleStop F τ) (hσ : AdmissibleStop F σ),
    let ρ := fun w => min (τ w) (σ w)
    let T := fun w => (ρ w).untopD (0 : ℝ≥0)
    let M := fun w => max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)
    let Y := fun w => M w - X (T w) w
    let A := fun w => Real.exp (-q * (T w : ℝ) + X (T w) w)
    (∀ᵐ w ∂P, ρ w ≠ ⊤) →
    Measurable (fun w => X (T w) w) →
    (∀ᵐ w ∂P, 0 ≤ Y w) →
    Integrable (russianGain X q x ρ) P →
    Integrable (russianGameGain X q x δ τ σ) P ∧
      ∀ᵐ w ∂P, russianGameGain X q x δ τ σ w =
        A w * (Real.exp (Y w) + if τ w ≤ σ w then 0 else δ)) := by
  exact ⟨gameOrderSqueeze, settledPayoff⟩
