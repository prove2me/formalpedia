-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4AffordableRecordWitness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:11:22.470922+00:00
-- url     : https://prove2.me/submissions/5c506033-0242-4f8f-8674-f9ba67a66873

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- If a funded policy has paid above a level by time t, that level was
affordable no later than t. The witness has both strictly larger raw reserve
and strictly larger right-continuous cumulative paid amount. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (y : ℝ) (hy : 0 ≤ y) (t : ℝ≥0) (ht : y < rightLimit D t ω) :
    ∃ s ≤ t, y < x+L.X s ω ∧ y < rightLimit D s ω := by
  let d (s : ℝ≥0) := D s ω
  let e (s : ℝ≥0) := rightLimit D s ω
  have hd : Monotone d := hD.1.2.1 ω
  have hde (s : ℝ≥0) : d s ≤ e s := by
    exact le_csInf (Set.range_nonempty _) (fun z ⟨r, hr⟩ => hr ▸ hd r.2.le)
  have he (s r : ℝ≥0) (hs : s < r) : e s ≤ d r := by
    exact csInf_le ⟨d s, fun z ⟨v,hz⟩ => hz ▸ hd v.2.le⟩ ⟨⟨r,hs⟩,rfl⟩
  let C : Set ℝ≥0 := {s | y < e s}
  have hne : C.Nonempty := ⟨t,ht⟩
  have hbd : BddBelow C := ⟨0,fun _ _ => zero_le⟩
  let a := sInf C
  have hat : a ≤ t := csInf_le hbd ht
  have hprev (r : ℝ≥0) (hr : r < a) : d r ≤ y :=
    (hde r).trans (le_of_not_gt (fun hm => hr.not_ge (csInf_le hbd (show r ∈ C from hm))))
  have hda : d a ≤ y := by
    by_cases h0 : a = 0
    · simpa [d,h0,hD.1.1 ω] using hy
    · have hpos : 0 < a := bot_lt_iff_ne_bot.mpr h0
      letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
      have hlim : Tendsto d (𝓝[<] a) (𝓝 (d a)) := (hD.1.2.2.1 ω a).mono Iio_subset_Iic_self
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hprev r hr
  by_cases hea : y < e a
  · have H := hD.2.2.1 ω a
    change e a-d a ≤ max 0 (x+L.X a ω-d a) at H
    rcases max_cases (0:ℝ) (x+L.X a ω-d a) with h | h <;> rw [h.1] at H
    · linarith
    · exact ⟨a,hat,by linarith,hea⟩
  · have hAfter (r : ℝ≥0) (hr : a < r) : y < d r := by
      obtain ⟨u,hu,hur⟩ := exists_lt_of_csInf_lt hne hr
      exact (show y < e u from hu).trans_le (he u r hur)
    have hMass : 0 < (dividendMeasure D ω) (Ioc (a:ℝ) (t:ℝ)) := by
      rw [LoeffenRenaud2010.Bridges.actual_dividend_stieltjes_cell_mass D hD.1 ω a t hat,
        ENNReal.ofReal_pos]
      change 0 < e t-e a
      exact sub_pos.mpr ((le_of_not_gt hea).trans_lt ht)
    let B : Set ℝ := {s | 0 ≤ s ∧ riskProcess L x D s.toNNReal ω < 0}
    have hFind : ∃ r ∈ Ioc (a:ℝ) (t:ℝ), r ∉ B := by
      by_contra! h
      exact (ne_of_gt hMass) (measure_mono_null (fun r hr => h r hr) (hD.2.2.2 ω))
    obtain ⟨r,hr,hB⟩ := hFind
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg a).trans hr.1.le
    have hrE : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0
    have hra : a < r.toNNReal := by exact_mod_cast (show (a:ℝ) < (r.toNNReal:ℝ) by rw [hrE]; exact hr.1)
    have hrt : r.toNNReal ≤ t := by exact_mod_cast (show (r.toNNReal:ℝ) ≤ (t:ℝ) by rw [hrE]; exact hr.2)
    have hRaw : d r.toNNReal ≤ x+L.X r.toNNReal ω :=
      sub_nonneg.mp (le_of_not_gt (fun h => hB ⟨hr0,h⟩))
    exact ⟨r.toNNReal,hrt,(hAfter _ hra).trans_le hRaw,(hAfter _ hra).trans_le (hde _)⟩
