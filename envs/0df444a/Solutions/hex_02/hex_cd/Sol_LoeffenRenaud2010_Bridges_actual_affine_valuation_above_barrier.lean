-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_valuation_above_barrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:49:15.826977+00:00
-- url     : https://prove2.me/submissions/aa65be5c-6540-4f3c-83b5-ba5765e8a5a2

import Theorems.hex_d5.hex_cf.Thm_AvramDividend_Classical_scaleFunction_derivZeroPlus_nonneg
import Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
import Theorems.hex_25.hex_38.Thm_LoeffenRenaud2010_lemma31
import Theorems.hex_3b.hex_f4.Thm_LoeffenRenaud2010_Bridges_actual_avram_above_barrier_terminal_transport
import Theorems.hex_52.hex_3e.Thm_LoeffenRenaud2010_Bridges_affine_terminal_integral_split
import Theorems.hex_b3.hex_fb.Thm_LoeffenRenaud2010_Bridges_strategy_value_realize_finite_rewards
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_3f.hex_19.Thm_AvramDividend_Classical_scaleDeriv_nonneg
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LeftRightNhds
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K b x : ℝ)
    (hb : 0 ≤ b) (hbx : b < x)
    (hboundary : LoeffenRenaud2010.strategyValue X q b S K (barrierStrategy X b b) =
      (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b b : EReal)) :
    LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
    LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal) := by
  let D := barrierStrategy X x b
  let E := barrierStrategy X b b
  let m := LoeffenRenaud2010.meanRate X
  have hx : 0 ≤ x := hb.trans hbx.le
  obtain ⟨hD,hcash⟩ := Loeffen2008.Full.proposition_one X hX hcomplete q hq W hW hreg b x hb hx
  obtain ⟨hE,hcashb⟩ := Loeffen2008.Full.proposition_one X hX hcomplete q hq W hW hreg b b hb hb
  obtain ⟨had,hT⟩ :=
    LoeffenRenaud2010.Bridges.actual_avram_above_barrier_terminal_transport X q x b S K hb hbx
  have hI := (LoeffenRenaud2010.lemma31 X hX hcomplete q hq W hW hreg hmean).2 b b hb le_rfl
  have hclock := AvramDividend.Classical.ruinTime_measurable X b E hE.1
  have hIE := (LoeffenRenaud2010.Bridges.affine_terminal_integral_split X q b S K hq.le E hclock hI).1
  have hID : Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P := hT.symm ▸ hIE
  have hc : dividendValue X q x D ≠ ⊤ := by rw [hcash]; exact ENNReal.ofReal_ne_top
  have hcb : dividendValue X q b E ≠ ⊤ := by rw [hcashb]; exact ENNReal.ofReal_ne_top
  have hB : 0 ≤ AvramDividend.Classical.barrierValue W b b := by
    have hn : 0 ≤ scaleDeriv W b := by
      by_cases h : b = 0
      · rw [scaleDeriv,if_pos h]
        exact AvramDividend.Classical.scaleFunction_derivZeroPlus_nonneg X q W hW
      · rw [scaleDeriv,if_neg h]
        exact EReal.coe_nonneg.mpr (AvramDividend.Classical.scaleDeriv_nonneg X q W hW b
          (lt_of_le_of_ne hb (Ne.symm h)))
    rw [AvramDividend.Classical.barrierValue,if_neg (not_lt_of_ge hb),if_pos le_rfl]
    unfold divE
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hW.2.1 b hb) (EReal.toReal_nonneg hn)
  have hXb : AvramDividend.Classical.barrierValue W b x =
      x-b + AvramDividend.Classical.barrierValue W b b := by
    simp [AvramDividend.Classical.barrierValue,not_lt_of_ge hx,not_lt_of_ge hb,not_le_of_gt hbx]
  have hCashReal : (dividendValue X q x D).toReal = x-b + (dividendValue X q b E).toReal := by
    rw [hcash,hcashb,hXb,ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr hbx.le) hB)]
  have hAt : (dividendValue X q b E).toReal +
      (∫ w, LoeffenRenaud2010.discountedTerminal X q b S K E w ∂P) =
        LoeffenRenaud2010.barrierValue W q m S K b b := by
    apply EReal.coe_eq_coe_iff.mp
    rw [← LoeffenRenaud2010.Bridges.strategy_value_realize_finite_rewards X q b S K hb E hcb hIE]
    exact hboundary
  refine ⟨had,?_⟩
  rw [LoeffenRenaud2010.Bridges.strategy_value_realize_finite_rewards X q x S K hx D hc hID,hT,hCashReal,
    add_assoc,hAt]
  congr 1
  simp [LoeffenRenaud2010.barrierValue,not_lt_of_ge hx,not_lt_of_ge hb,not_le_of_gt hbx]
  <;> ring
