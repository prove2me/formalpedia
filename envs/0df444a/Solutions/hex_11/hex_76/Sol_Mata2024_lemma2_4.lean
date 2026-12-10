-- Prove2me | solution 1 for Mata2024.lemma2_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:18:12.594351+00:00
-- url     : https://prove2.me/submissions/7b9429bd-f546-4570-8b39-a4c03c8f8255
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Theorems.hex_c6.hex_27.Thm_Noba2021_Bridges_cashSlopeThresholdMaximum
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_65.hex_3e.Thm_Mata2024_barrier_cash_derivatives
import Theorems.hex_46.hex_2c.Thm_Mata2024_barrier_terminal_derivative
import Theorems.hex_7c.hex_68.Thm_Mata2024_zero_barrier_limit
import Theorems.hex_8a.hex_09.Thm_Mata2024_Bridges_occupationWidthLipschitz
import Theorems.hex_5c.hex_61.Thm_Mata2024_Bridges_positiveCashWidthContinuousFromUnitMoment
import Theorems.hex_69.hex_60.Thm_Mata2024_Bridges_gDecomposition
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  ∀ x b : ℝ, Eligible M b → barrierValue M q r β b x w ≤ barrierValue M q r β (candidate M (q+r) r β w) x w := by
  intro x
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let α := q+r
  let c := candidate M α r β w
  let A (b : ℝ) := fullOccupation M α x (barrier M b x) w
  let f (b : ℝ) := barrierValue M q r β b x w
  let d (b : ℝ) := nuX M α x b * (g M α r β w b-1)/(1-nu M α b*nuX M α 0 b)
  let L := β*α/r
  have ha : 0 < α := add_pos hq hr
  have hL0 : 0 ≤ L := div_nonneg (mul_nonneg (zero_lt_one.trans hβ).le ha.le) hr.le
  have hL (u : ℝ) (hu : 0 ≤ u) (v : ℝ) (huv : u ≤ v) : |w v-w u| ≤ L*(v-u) := by
    obtain ⟨h0,h1⟩ := hw.2.2.2.1 u hu v huv
    rwa [abs_of_nonneg h0]
  obtain ⟨_,hc,hcel,hbelow,habove,_,_⟩ := Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw
  have hAo : ContinuousOn A (Ioi 0) := by
    intro b hb
    have Hb : 0 < b := hb
    have hcont : ContinuousAt A b := by
      change Tendsto A (𝓝 b) (𝓝 (A b))
      rw [tendsto_iff_dist_tendsto_zero]
      have hB : Tendsto (fun u : ℝ => L*|u-b|/α) (𝓝 b) (𝓝 0) := by
        have hI : Tendsto (fun u : ℝ => u) (𝓝 b) (𝓝 b) := tendsto_id
        simpa using (tendsto_const_nhds.mul (hI.sub_const b).abs).div_const α
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
        (Eventually.of_forall (fun _ => dist_nonneg)) ?_
      filter_upwards [Ioi_mem_nhds Hb] with u hu
      rcases lt_trichotomy b u with hlu|he|hul
      · simpa only [Real.dist_eq,A,abs_of_nonneg (sub_nonneg.mpr hlu.le)] using
          Mata2024.Bridges.occupationWidthLipschitz P F M α x b u L ha (Or.inl Hb) hlu w hw.1 hL hL0
      · simp [← he]
      · rw [Real.dist_eq,abs_sub_comm (A u),abs_of_nonpos (sub_nonpos.mpr hul.le),neg_sub]
        exact Mata2024.Bridges.occupationWidthLipschitz P F M α x u b L ha (Or.inl hu) hul w hw.1 hL hL0
    exact hcont.continuousWithinAt
  have hCont : ContinuousOn (VL M α x) (Ioi 0) ∧ ContinuousOn (VR M α x) (Ioi 0) :=
    Mata2024.Bridges.positiveCashWidthContinuousFromUnitMoment P F N hM.1 α ha x
  have hf : ContinuousOn f (Ioi 0) :=
    (hCont.1.sub (continuousOn_const.mul hCont.2)).add (continuousOn_const.mul hAo)
  have hc0 (hBV : BV M) : ContinuousWithinAt f (Ioi 0) 0 :=
    Mata2024.zero_barrier_limit P F M hM q r β hq hr hβ w hw hBV x
  have hD (b : ℝ) (hb : 0 < b) :
      Tendsto (fun ε : ℝ => (f (b+ε)-f b)/ε) (𝓝[>] 0) (𝓝 (d b)) := by
    let den := 1-nu M α b*nuX M α 0 b
    obtain ⟨hden,hDL,hDR⟩ := Mata2024.barrier_cash_derivatives P F M hM α b x ha hb
    have hDA := Mata2024.barrier_terminal_derivative P F M hM q r β hq hr hβ w hw b x hb
    have hT := (hDL.sub ((tendsto_const_nhds (x := β)).mul hDR)).add ((tendsto_const_nhds (x := r)).mul hDA)
    have hM' := Mata2024.Bridges.gDecomposition P F M α r β b ha hr hb.le w hw
    have hEq : -nuX M α x b/den - β*(-nuX M α x b*nu M α b/den) +
        r*(nuX M α x b*Hres M α b (rightSlope w) b / den) = d b := by
      dsimp [d,den]
      rw [hM']
      field_simp [show 1-nu M α b*nuX M α 0 b ≠ 0 from hden.ne']
      ring
    change Tendsto _ _ (𝓝 (-nuX M α x b/den - β*(-nuX M α x b*nu M α b/den) +
        r*(nuX M α x b*Hres M α b (rightSlope w) b / den))) at hT
    rw [hEq] at hT
    refine hT.congr' ?_
    exact Eventually.of_forall (fun e => by dsimp [f,A,barrierValue,v]; ring)
  have hlo (a : ℝ) (hpa : 0 < a) (hac : a < c) : 0 ≤ d a := by
    have H := Noba2021.Bridges.discountedBarrierDenominator N α a ha hpa
    exact div_nonneg (mul_nonneg (H.2.2.1 x).1
      (sub_nonneg.mpr (hbelow a hpa.le hac))) H.2.2.2.le
  have hhi (a : ℝ) (hca : c < a) : d a ≤ 0 := by
    have H := Noba2021.Bridges.discountedBarrierDenominator N α a ha (hc.trans_lt hca)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (H.2.2.1 x).1
      (sub_nonpos.mpr (habove a hca.le))) H.2.2.2.le
  have hm := Noba2021.Bridges.cashSlopeThresholdMaximum f d c hc hf hD hlo hhi (fun h => by
    have hBV : BV M := hcel.elim (fun h₀ => False.elim (by linarith)) (fun H => H.2)
    exact hc0 hBV)
  intro a ha'
  change f a ≤ f c
  rcases ha' with hp|⟨rfl,hBV⟩
  · exact hm a hp
  · rcases eq_or_lt_of_le hc with h|h
    · exact (congrArg f h).le
    · have hcl : (0:ℝ) ∈ closure (Ioo 0 c) := by
        rw [closure_Ioo h.ne]
        exact ⟨le_rfl,h.le⟩
      exact ((hc0 hBV).mono (fun t ht => ht.1)).closure_le hcl continuousWithinAt_const
        (fun t ht => hm t ht.1)
