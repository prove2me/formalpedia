-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scalePairDiscountConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:26:39.068285+00:00
-- url     : https://prove2.me/submissions/8af9812e-e779-49f8-b3ce-6afd2717c5a5

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_ce.hex_4e.Thm_RefractedLevy2010_Bridges_scalePointwiseDiscountLimit
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_70.hex_d8.Thm_RefractedLevy2010_Bridges_spatialMonotoneScaleLocalUniform

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q Q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 q))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ x, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))) ∧
    (∀ x, Tendsto (fun n => Vn n x) atTop (𝓝 (V x))) ∧
    ∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K →
      TendstoUniformlyOn Wn W atTop K ∧ TendstoUniformlyOn Vn V atTop K := by
  obtain ⟨s,hs,hTail⟩ := Bridges.shiftedExponentCommonTail X δ Q hδ (hq.trans hQ)
  have hs0 := zero_le_one.trans hs
  have toScale (u : ℝ) (F : ℝ → ℝ) (hF : IsScaleFunction X u F) : IsScale X.ψ u F :=
    ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,fun θ hθ H => by simpa only [neg_mul] using hF.2.2.2.2 θ hθ H⟩
  have hWp := Bridges.scalePointwiseDiscountLimit X.ψ q qn hLim W Wn (toScale q W hW)
    (fun n => toScale (qn n) (Wn n) (hWn n)) s hs0
    (fun θ H => hQ.trans_lt (hTail θ H).2) (fun n θ H => (hqn n).2.trans_lt (hTail θ H).2)
  have hVp := Bridges.scalePointwiseDiscountLimit (fun θ => X.ψ θ-δ*θ) q qn hLim V Vn hV hVn s hs0
    (fun θ H => hQ.trans_lt (hTail θ H).1) (fun n θ H => (hqn n).2.trans_lt (hTail θ H).1)
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hW0 : ∀ n, Wn n 0 = W 0 := fun n =>
    (Bridges.scaleOriginExactWithoutStanding X hXno (qn n) (hqn n).1 _ (hWn n)).trans
      (Bridges.scaleOriginExactWithoutStanding X hXno q hq _ hW).symm
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYno : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hB : X.BoundedVariation := by simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have hd : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hB)
    exact hd.not_ge H.2
  have shifted (u : ℝ) (F : ℝ → ℝ) (hF : IsScale (fun θ => X.ψ θ-δ*θ) u F) :
      IsScaleFunction Y u F := by
    refine ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hF.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hV0 : ∀ n, Vn n 0 = V 0 := fun n =>
    (Bridges.scaleOriginExactWithoutStanding Y hYno (qn n) (hqn n).1 _ (shifted _ _ (hVn n))).trans
      (Bridges.scaleOriginExactWithoutStanding Y hYno q hq _ (shifted _ _ hV)).symm
  have hWa (x : ℝ) : Tendsto (fun n => Wn n x) atTop (𝓝 (W x)) := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp only [hW.1 x h,(hWn _).1 x h,tendsto_const_nhds]
    · simp only [hW0,tendsto_const_nhds]
    · exact hWp x h
  have hVa (x : ℝ) : Tendsto (fun n => Vn n x) atTop (𝓝 (V x)) := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp only [hV.1 x h,(hVn _).1 x h,tendsto_const_nhds]
    · simp only [hV0,tendsto_const_nhds]
    · exact hVp x h
  exact ⟨hWa,hVa,fun K hK hKC => ⟨
    Bridges.spatialMonotoneScaleLocalUniform Wn W hW.2.2.1 (fun n => (hWn n).2.2.2.1)
      (fun x _ => hWa x) K hK hKC,
    Bridges.spatialMonotoneScaleLocalUniform Vn V hV.2.2.1 (fun n => (hVn n).2.2.2.1)
      (fun x _ => hVa x) K hK hKC⟩⟩
