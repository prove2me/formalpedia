-- Prove2me | solution 1 for MFIrrev.Equilibrium.setting_markov_M
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:31:15.18127+00:00
-- url     : https://prove2.me/submissions/d5ff17f8-10dd-4442-b374-ebed301adc4e

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
import Theorems.hex_2e.hex_f3.Thm_MFIrrev_Equilibrium_setting_markov
import Theorems.hex_6b.hex_fb.Thm_MFIrrev_Equilibrium_M_shift_functional

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

open MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a p : ℕ) {γ : Type} [MeasurableSpace γ]
    (Z : Ω → γ) (hZ : Measurable[S.ℱ ((a : ℝ≥0) / 2 ^ p)] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω, Φ (Z ω) (fun r => S.M ((a : ℝ≥0) / 2 ^ p + r) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫⁻ ω', Φ (Z ω) (fun r => S.M r ω') (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by
  obtain ⟨Mf, hMf, hid⟩ := M_shift_functional m P S hS
  set s : ℝ≥0 := (a : ℝ≥0) / 2 ^ p with hs
  -- the composite functional
  set Φ' : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞ := fun z b e => Φ z (Mf (b, e)) e with hΦ'
  have hΦ'm : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ' q.1 q.2.1 q.2.2 := by
    have : (fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ' q.1 q.2.1 q.2.2) =
        (fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) ∘
          (fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => (q.1, (Mf q.2, q.2.2))) := rfl
    rw [this]
    exact hΦ.comp (measurable_fst.prodMk ((hMf.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)))
  have h1 : ∫⁻ ω, Φ (Z ω) (fun r => S.M (s + r) ω - S.M s ω) (fun r => S.ε (s + r) ω) ∂P =
      ∫⁻ ω, Φ' (Z ω) (fun t => S.B (s + t) ω - S.B s ω) (fun t => S.ε (s + t) ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hid a p] with ω hω
    simp only [hΦ']
    congr 1
    funext r
    exact hω r
  rw [h1, setting_markov m P S hS s Z hZ Φ' hΦ'm]
  -- identify `Mf (B, ε)` with `M` under each conditional law
  have h0 : ∀ᵐ ω' ∂P, Mf (fun t => S.B t ω', fun t => S.ε t ω') = fun r => S.M r ω' := by
    filter_upwards [hid 0 0, hS.2.2.1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω' hω' hB0
    funext r
    have e0 : ((0 : ℕ) : ℝ≥0) / 2 ^ 0 = 0 := by simp
    have h := hω' r
    simp only [e0, zero_add] at h
    rw [hS.2.2.2.2.2.2.2.2.2 ω', sub_zero] at h
    rw [h]
    congr 2
    funext u
    rw [hB0, sub_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine lintegral_congr fun ω => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [cond_absolutelyContinuous.ae_le h0] with ω' hω'
  simp only [hΦ', hω']
