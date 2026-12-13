-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rootTailAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:28.849538+00:00
-- url     : https://prove2.me/submissions/d5b3e11a-1d60-4acb-9e96-d36e677840e5

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ q r b : ℝ) (hδ : 0 < δ) (hq : 0 ≤ q) (hr : 0 < r) (hb : 0 ≤ b)
    (hrψ : X.ψ r-q = δ*r) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    let L := ∫ y in (0 : ℝ)..b, Real.exp (-r*y)*W y
    r * tailLaplace W r b = δ⁻¹-r*L ∧
    tailLaplace (deriv W) r b = δ⁻¹-r*L-Real.exp (-r*b)*W b := by
  intro L
  have hqr : q < X.ψ r := by linarith [mul_pos hδ hr]
  have hI : IntegrableOn (fun y => Real.exp (-r*y)*W y) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hqr).1
  have hTotal : (∫ y in Ioi (0 : ℝ),Real.exp (-r*y)*W y) = (δ*r)⁻¹ := by
    simpa only [neg_mul,hrψ] using (hW.2.2.2.2 r hr.le hqr).2
  have hUnion : Ioc (0 : ℝ) b ∪ Ioi b = Ioi 0 := by
    ext y
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (H | H); exact H.1; exact hb.trans_lt H
    · intro H
      by_cases hy : y ≤ b
      · exact Or.inl ⟨H,hy⟩
      · exact Or.inr (lt_of_not_ge hy)
  have hd : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := disjoint_left.mpr fun _ H J => J.not_ge H.2
  have hTail : L+tailLaplace W r b = (δ*r)⁻¹ := by
    rw [← hTotal,← hUnion,setIntegral_union hd measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
      (hI.mono_set (Ioi_subset_Ioi hb))]
    dsimp only [L,tailLaplace]
    rw [intervalIntegral.integral_of_le hb]
  have hRt : r * tailLaplace W r b = δ⁻¹-r*L := by
    have H := congrArg (r * ·) hTail
    have K : r*(δ*r)⁻¹ = δ⁻¹ := by field_simp [hδ.ne',hr.ne']
    rw [K] at H
    linarith
  have hD := (Bridges.scaleDerivativeTailFormula X hX q hq W hW b r hb hr
    (hI.mono_set (Ioi_subset_Ioi hb))).2
  exact ⟨hRt,hD.trans (congrArg (fun z => z-Real.exp (-r*b)*W b) hRt)⟩
