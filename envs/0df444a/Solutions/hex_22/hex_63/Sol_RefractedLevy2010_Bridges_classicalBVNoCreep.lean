-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalBVNoCreep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:55:13.647546+00:00
-- url     : https://prove2.me/submissions/0b7e9245-fc03-4a41-b043-5894ecf85572

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_b2.hex_4b.Thm_AvramDividend_Classical_p2m81_bv_strict_lower_exit_no_creeping_ae_no_standing_public

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0)) (hBV : X.BoundedVariation)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) :
    let U := baseProcess X x
    ∀ᵐ ω ∂P, lower U 0 ω < upper U a ω →
      U (lower U 0 ω).toNNReal ω ≠ 0 := by
  let δ := X.drift/2
  have hd : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hBV,h⟩)
  have hδ : RefractedLevy2010.Standing X δ := ⟨half_pos hd,fun _ => half_lt_self hd⟩
  obtain ⟨W,V,p,r,hW,_,hp,_,hpr⟩ := RefractedLevy2010.scalePair X δ hδ 1 zero_le_one
  have H := p2m81_bv_strict_lower_exit_no_creeping_ae_no_standing_public X 1 p one_pos
    (hpr one_pos).1 hp.1.2 W hW hBV a x ha hx.1 hx.2
  let U := baseProcess X x
  filter_upwards [H] with ω hω hτ
  have hL : lower U 0 ω = ⨅ (t : ℝ≥0) (_ : X.X t ω < -x), (t : ℝ≥0∞) := by
    apply iInf_congr
    intro t
    apply congrArg (fun P : Prop => ⨅ (_ : P), (t : ℝ≥0∞))
    apply propext
    constructor
    · rintro ⟨ht,hv⟩
      change x+X.X t ω < 0 at hv
      linarith
    · intro h
      refine ⟨?_,?_⟩
      · by_contra! ht
        have ht0 : t = 0 := le_antisymm ht zero_le
        rw [ht0,X.X_zero] at h
        linarith [hx.1]
      · change x+X.X t ω < 0
        linarith
  have hU : upper U a ω = ⨅ (t : ℝ≥0) (_ : a-x < X.X t ω), (t : ℝ≥0∞) := by
    apply iInf_congr
    intro t
    apply congrArg (fun P : Prop => ⨅ (_ : P), (t : ℝ≥0∞))
    apply propext
    constructor
    · rintro ⟨ht,hv⟩
      change a < x+X.X t ω at hv
      linarith
    · intro h
      refine ⟨?_,?_⟩
      · by_contra! ht
        have ht0 : t = 0 := le_antisymm ht zero_le
        rw [ht0,X.X_zero] at h
        linarith [hx.2]
      · change a < x+X.X t ω
        linarith
  rw [hL,hU] at hτ
  rw [hL]
  exact hω hτ
