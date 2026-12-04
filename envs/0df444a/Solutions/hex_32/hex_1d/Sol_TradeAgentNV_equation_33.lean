-- Prove2me | solution 1 for TradeAgentNV.equation_33
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:56:27.239424+00:00
-- url     : https://prove2.me/submissions/b47e0b02-7b6b-4122-bd36-6514c15a852f

import Mathlib
import Definitions.hex_d6.hex_49.Def_TradeAgentNV_winProb
import Definitions.hex_ec.hex_bf.Def_TradeAgentNV_expProfit
import Definitions.hex_48.hex_17.Def_TradeAgentNV_expBenefit
import Definitions.hex_91.hex_9e.Def_TradeAgentNV_Assumption1
import Theorems.hex_4a.hex_1c.Thm_TradeAgentNV_equation_31

open MeasureTheory ProbabilityTheory TradeAgentNV

theorem solution
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z U : Ω → ℝ) (hZ : Measurable Z) (hU : Measurable U) (hZU : IndepFun Z U P)
    (hZ0 : P.real {ω | Z ω ≤ 0} = 0)
    (w' : ℝ → ℝ)
    (hw : ∀ b, 0 ≤ b → HasDerivWithinAt (winProb P Z) (w' b) (Set.Ici 0) b)
    (hw'pos : ∀ b, 0 ≤ b → 0 < w' b)
    (hU01 : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0 : ℝ) 1) (hEU : 0 < ∫ ω, U ω ∂P)
    (r t h π D q : ℝ) (hr : 0 < r) (ht : 0 < t) (hh : 0 < h) (hπ : 0 < π) (hD : 0 < D)
    (hq : 0 < q) (hrtπ : 0 < r - t + π)
    (hR : 0 < expBenefit P U r t h π D q) (hA : Assumption1 (winProb P Z) w') :
    ∃! bo, 0 ≤ bo ∧ bo + winProb P Z bo / w' bo = expBenefit P U r t h π D q / q := by
  let w : ℝ → ℝ := winProb P Z
  let V : ℝ → ℝ := fun b => expProfit P Z U r t h π D q b
  let R : ℝ := expBenefit P U r t h π D q
  let K : ℝ := R / q
  have hK : 0 < K := div_pos hR hq
  have h31 := equation_31 Ω P Z U hZ hU hZU hZ0 w' hw hw'pos hU01 hEU
    r t h π D q hr ht hh hπ hD hq hrtπ
  have hw0 : w 0 = 0 := hZ0
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    fun b hb => (hw b hb).continuousWithinAt
  have hw_mono : StrictMonoOn w (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hw_cont
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := hx
    have hda : HasDerivAt w (w' x) x := (hw x hx_pos.le).hasDerivAt (Ici_mem_nhds hx_pos)
    rw [hda.deriv]
    exact hw'pos x hx_pos.le
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun b hb => (h31 b hb).1.continuousWithinAt
  have hV_cont_Icc : ContinuousOn V (Set.Icc 0 K) :=
    hV_cont.mono (fun x hx => hx.1)
  obtain ⟨bo, hbo_mem, hbo_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hK.le) hV_cont_Icc
  have hbo_ne0 : bo ≠ 0 := by
    intro hbo0
    subst hbo0
    have hV'0 : HasDerivWithinAt V (w' 0 * R) (Set.Ici 0) 0 := by
      have h0 := (h31 0 le_rfl).1
      have hval : w' 0 * R - w' 0 * 0 * q - w 0 * q = w' 0 * R := by
        rw [hw0]; ring
      simpa only [V, R, w, hval] using h0
    have hpos : 0 < w' 0 * R := mul_pos (hw'pos 0 le_rfl) hR
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hV'0).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} from fun x (hx : 0 < x) => ⟨hx.le, hx.ne'⟩))
    have hev1 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < slope V 0 x :=
      htend.eventually (lt_mem_nhds hpos)
    have hev2 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioo 0 K :=
      Ioo_mem_nhdsGT hK
    obtain ⟨x, hx_slope, hx_Ioo⟩ := (hev1.and hev2).exists
    rw [slope_def_field, sub_zero] at hx_slope
    have hVx : V 0 < V x := by
      have := (div_pos_iff_of_pos_right hx_Ioo.1).mp hx_slope
      linarith
    exact not_lt.mpr (hbo_max ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩) hVx
  have hbo_neK : bo ≠ K := by
    intro hboK
    subst hboK
    have hwK : 0 < w K := by
      have := hw_mono (le_rfl : (0 : ℝ) ≤ 0) hK.le hK
      linarith [hw0]
    have hV'K : HasDerivAt V (-(w K * q)) K := by
      have hK_deriv := (h31 K hK.le).1.hasDerivAt (Ici_mem_nhds hK)
      have hval : w' K * R - w' K * K * q - w K * q = -(w K * q) := by
        have hKq : K * q = R := div_mul_cancel₀ R hq.ne'
        rw [← hKq]; ring
      simpa only [V, R, w, hval] using hK_deriv
    have hneg : -(w K * q) < 0 := neg_lt_zero.mpr (mul_pos hwK hq)
    have htend := (hasDerivAt_iff_tendsto_slope.mp hV'K).mono_left
      (nhdsWithin_mono K (show Set.Iio K ⊆ {K}ᶜ from fun x hx => hx.ne))
    have hev1 : ∀ᶠ x in nhdsWithin K (Set.Iio K), slope V K x < 0 :=
      htend.eventually (gt_mem_nhds hneg)
    have hev2 : ∀ᶠ x in nhdsWithin K (Set.Iio K), x ∈ Set.Ioo 0 K :=
      Ioo_mem_nhdsLT hK
    obtain ⟨x, hx_slope, hx_Ioo⟩ := (hev1.and hev2).exists
    rw [slope_def_field] at hx_slope
    have hxK_neg : x - K < 0 := sub_neg.mpr hx_Ioo.2
    have hVx : V K < V x := by
      have hmul : 0 < (V x - V K) / (x - K) * (x - K) := mul_pos_of_neg_of_neg hx_slope hxK_neg
      rw [div_mul_cancel₀ _ hxK_neg.ne] at hmul
      linarith
    exact not_lt.mpr (hbo_max ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩) hVx
  have hbo_pos : 0 < bo := lt_of_le_of_ne hbo_mem.1 (Ne.symm hbo_ne0)
  have hbo_ltK : bo < K := lt_of_le_of_ne hbo_mem.2 hbo_neK
  have hloc : IsLocalMax V bo := hbo_max.isLocalMax (Icc_mem_nhds hbo_pos hbo_ltK)
  have hda : HasDerivAt V (w' bo * q * (K - bo - w bo / w' bo)) bo := by
    have h := (h31 bo hbo_mem.1).1.hasDerivAt (Ici_mem_nhds hbo_pos)
    rw [(h31 bo hbo_mem.1).2] at h
    exact h
  have hzero : w' bo * q * (K - bo - w bo / w' bo) = 0 := hloc.hasDerivAt_eq_zero hda
  have hbo_eq : bo + w bo / w' bo = K := by
    have hmul_ne : w' bo * q ≠ 0 := (mul_pos (hw'pos bo hbo_mem.1) hq).ne'
    have hsub : K - bo - w bo / w' bo = 0 := (mul_eq_zero.mp hzero).resolve_left hmul_ne
    linarith
  refine ⟨bo, ⟨hbo_mem.1, hbo_eq⟩, ?_⟩
  intro b' ⟨hb'0, hb'eq⟩
  exact hA.injOn hb'0 hbo_mem.1 (hb'eq.trans hbo_eq.symm)
