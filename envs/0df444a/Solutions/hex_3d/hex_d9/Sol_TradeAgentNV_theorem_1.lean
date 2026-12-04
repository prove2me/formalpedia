-- Prove2me | solution 1 for TradeAgentNV.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:57:26.166531+00:00
-- url     : https://prove2.me/submissions/612be014-3d29-4976-af8f-d6c0e1bd88a7

import Mathlib
import Definitions.hex_d6.hex_49.Def_TradeAgentNV_winProb
import Definitions.hex_ec.hex_bf.Def_TradeAgentNV_expProfit
import Definitions.hex_48.hex_17.Def_TradeAgentNV_expBenefit
import Definitions.hex_a2.hex_1d.Def_TradeAgentNV_salesSupplyRatio
import Definitions.hex_91.hex_9e.Def_TradeAgentNV_Assumption1
import Definitions.hex_e6.hex_57.Def_TradeAgentNV_optimalBids
import Definitions.hex_92.hex_84.Def_TradeAgentNV_Unimodal
import Theorems.hex_be.hex_47.Thm_TradeAgentNV_equation_8
import Theorems.hex_4a.hex_1c.Thm_TradeAgentNV_equation_31
import Theorems.hex_32.hex_1d.Thm_TradeAgentNV_equation_33
import Theorems.hex_63.hex_f9.Thm_TradeAgentNV_equations_34_35
import Theorems.hex_d4.hex_2e.Thm_TradeAgentNV_equation_37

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
    (hq : 0 < q) (hrtπ : 0 < r - t + π) :
    let w := winProb P Z
    let V := fun b => expProfit P Z U r t h π D q b
    let ρ := rho r t h π
    let κ := ρ * ∫ ω, min (U ω) (D / q) ∂P - h * ∫ ω, U ω ∂P
    -- (i)
    (salesSupplyRatio P U D q ≤ h / ρ →
        StrictAntiOn V (Set.Ici 0) ∧ optimalBids V = {0}) ∧
    -- (ii)
    (h / ρ < salesSupplyRatio P U D q → Assumption1 w w' →
        Unimodal V ∧ ∃ b, 0 < b ∧ optimalBids V = {b}) ∧
    -- (iii)
    (Assumption1 w w' →
        (salesSupplyRatio P U D q ≤ h / ρ → optimalBids V = {0}) ∧
        (h / ρ < salesSupplyRatio P U D q →
          ∃ bo, bo + w bo / w' bo = κ ∧ (∀ b, 0 ≤ b → b + w b / w' b = κ → b = bo) ∧
            0 < bo ∧ bo < κ ∧ optimalBids V = {bo})) ∧
    -- (iv)
    (Assumption1 w w' → h / ρ < D / q →
        ∃ bo, 0 < bo ∧ bo + w bo / w' bo = κ ∧ optimalBids V = {bo}) := by
  dsimp only
  let w : ℝ → ℝ := winProb P Z
  let V : ℝ → ℝ := fun b => expProfit P Z U r t h π D q b
  let ρ : ℝ := rho r t h π
  let R : ℝ := expBenefit P U r t h π D q
  let κ : ℝ := ρ * ∫ ω, min (U ω) (D / q) ∂P - h * ∫ ω, U ω ∂P
  have h8 := equation_8 Ω P U hU hU01 hEU r t h π D q hr ht hh hπ hD hq hrtπ
  have hR_iff : 0 < R ↔ h / ρ < salesSupplyRatio P U D q := h8.1.trans h8.2
  have h31 := equation_31 Ω P Z U hZ hU hZU hZ0 w' hw hw'pos hU01 hEU
    r t h π D q hr ht hh hπ hD hq hrtπ
  have hw0 : w 0 = 0 := hZ0
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    fun b hb => (hw b hb).continuousWithinAt
  have hw_mono : StrictMonoOn w (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hw_cont
    intro x hx
    rw [interior_Ici] at hx
    have hda : HasDerivAt w (w' x) x := (hw x hx.le).hasDerivAt (Ici_mem_nhds hx)
    rw [hda.deriv]
    exact hw'pos x hx.le
  have hκ_eq : R / q = κ := by
    have hmin : (fun ω => min (q * U ω) D) = fun ω => q * min (U ω) (D / q) := by
      funext ω
      rw [mul_min_of_nonneg _ _ hq.le, mul_div_cancel₀ D hq.ne']
    have hint : ∫ ω, min (q * U ω) D ∂P = q * ∫ ω, min (U ω) (D / q) ∂P := by
      rw [hmin, integral_const_mul]
    simp only [R, expBenefit, κ, ρ]
    rw [hint]
    have hqne : q ≠ 0 := hq.ne'
    field_simp
  have hpart1 : salesSupplyRatio P U D q ≤ h / ρ →
      StrictAntiOn V (Set.Ici 0) ∧ optimalBids V = {0} := by
    intro hle
    have hR_le : R ≤ 0 := not_lt.mp (fun hlt => not_lt.mpr hle (hR_iff.mp hlt))
    have hV_cont : ContinuousOn V (Set.Ici 0) :=
      fun b hb => (h31 b hb).1.continuousWithinAt
    have hanti : StrictAntiOn V (Set.Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 0) hV_cont
      intro x hx
      rw [interior_Ici] at hx
      have hx_pos : (0 : ℝ) < x := hx
      have hda := (h31 x hx_pos.le).1.hasDerivAt (Ici_mem_nhds hx_pos)
      rw [hda.deriv, (h31 x hx_pos.le).2]
      have hwx : 0 < w x := by
        have := hw_mono (le_rfl : (0 : ℝ) ≤ 0) hx_pos.le hx_pos
        linarith [hw0]
      have hdiv_pos : 0 < w x / w' x := div_pos hwx (hw'pos x hx_pos.le)
      have hRq_le : R / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hR_le hq.le
      have hneg : R / q - x - w x / w' x < 0 := by linarith
      exact mul_neg_of_pos_of_neg (mul_pos (hw'pos x hx_pos.le) hq) hneg
    refine ⟨hanti, ?_⟩
    ext b
    simp only [optimalBids, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hb0, hbmax⟩
      by_contra hne
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hne)
      exact not_lt.mpr (hbmax 0 le_rfl) (hanti (le_rfl : (0 : ℝ) ≤ 0) hb0 hb_pos)
    · rintro rfl
      exact ⟨le_rfl, fun b' hb'0 => hanti.antitoneOn (le_rfl : (0 : ℝ) ≤ 0) hb'0 hb'0⟩
  have hpart3_pos : Assumption1 w w' → h / ρ < salesSupplyRatio P U D q →
      ∃ bo, bo + w bo / w' bo = κ ∧ (∀ b, 0 ≤ b → b + w b / w' b = κ → b = bo) ∧
        0 < bo ∧ bo < κ ∧ Unimodal V ∧ optimalBids V = {bo} := by
    intro hA hgt
    have hR_pos : 0 < R := hR_iff.mpr hgt
    obtain ⟨bo, ⟨hbo0, hbo_eq⟩, hbo_uniq⟩ :=
      equation_33 Ω P Z U hZ hU hZU hZ0 w' hw hw'pos hU01 hEU
        r t h π D q hr ht hh hπ hD hq hrtπ hR_pos hA
    have ⟨hmono, hanti, hopt⟩ :=
      equations_34_35 Ω P Z U hZ hU hZU hZ0 w' hw hw'pos hU01 hEU
        r t h π D q hr ht hh hπ hD hq hrtπ hR_pos hA bo hbo0 hbo_eq
    have hbo_pos : 0 < bo := by
      refine lt_of_le_of_ne hbo0 ?_
      intro h0
      rw [← h0, show winProb P Z 0 = 0 from hZ0, zero_div, add_zero] at hbo_eq
      exact (div_pos hR_pos hq).ne' hbo_eq.symm
    have hbo_lt : bo < κ := by
      have hwbo : 0 < w bo := by
        have := hw_mono (le_rfl : (0 : ℝ) ≤ 0) hbo0 hbo_pos
        linarith [hw0]
      have hdiv_pos : 0 < w bo / w' bo := div_pos hwbo (hw'pos bo hbo0)
      linarith [hbo_eq, hκ_eq]
    refine ⟨bo, hbo_eq.trans hκ_eq, ?_, hbo_pos, hbo_lt, ⟨bo, hbo0, hmono, hanti⟩, hopt⟩
    intro b hb0 hbeq
    exact hbo_uniq b ⟨hb0, hbeq.trans hκ_eq.symm⟩
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro hgt hA
    obtain ⟨bo, _, _, hbo_pos, _, huni, hopt⟩ := hpart3_pos hA hgt
    exact ⟨huni, bo, hbo_pos, hopt⟩
  · intro hA
    refine ⟨fun hle => (hpart1 hle).2, fun hgt => ?_⟩
    obtain ⟨bo, hbo_eq, hbo_uniq, hbo_pos, hbo_lt, _, hopt⟩ := hpart3_pos hA hgt
    exact ⟨bo, hbo_eq, hbo_uniq, hbo_pos, hbo_lt, hopt⟩
  · intro hA hDq
    have hgt : h / ρ < salesSupplyRatio P U D q :=
      (equation_37 Ω P U hU hU01 hEU r t h π D q hr ht hh hπ hD hq hrtπ hDq).2
    obtain ⟨bo, hbo_eq, _, hbo_pos, _, _, hopt⟩ := hpart3_pos hA hgt
    exact ⟨bo, hbo_pos, hbo_eq, hopt⟩
