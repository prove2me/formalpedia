-- Prove2me | solution 1 for Mata2024.Bridges.switchOptimalValueFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:45:41.038199+00:00
-- url     : https://prove2.me/submissions/b5da5be0-32f5-474a-9952-4ba0ccfcb839

import Theorems.hex_86.hex_ad.Thm_Mata2024_Bridges_switchCashUpperBoundWithEnvelope
import Theorems.hex_29.hex_f0.Thm_Mata2024_Bridges_switchFeasibleInjectionPolicy
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (β : ℝ) (hβ : 1 < β) (i : E) :
    ∃ C : ℝ, ∀ x ≥ 0,
      switchOpt S β x i = (V S β x i : EReal) ∧ V S β x i ≤ x+C ∧
        ∀ π : Policy Ω, switchAdmissible S i x π → switchNPV S i π.L < ⊤ := by
  obtain ⟨B,hB,hCB⟩ := Mata2024.Bridges.switchCashUpperBoundWithEnvelope S hS i
  obtain ⟨π₀,_,hπ₀⟩ := Mata2024.Bridges.switchFeasibleInjectionPolicy S hS i
  refine ⟨B.toReal,fun x hx => ?_⟩
  have hFin (π : Policy Ω) (hπ : switchAdmissible S i x π) : switchNPV S i π.L < ⊤ :=
    (hCB x hx π hπ).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hB⟩,hπ.2.2⟩)
  have he (π : Policy Ω) (hp : switchAdmissible S i x π) :
      switchValue S β i π = (((switchNPV S i π.L).toReal-β*(switchNPV S i π.R).toReal) : ℝ) := by
    unfold switchValue
    rw [← EReal.coe_ennreal_toReal (hFin π hp).ne,← EReal.coe_ennreal_toReal hp.2.2.ne,
      ← EReal.coe_mul,← EReal.coe_sub]
  have htop : switchOpt S β x i ≤ ((x+B.toReal : ℝ) : EReal) := by
    unfold switchOpt
    apply iSup_le
    intro π
    rw [he π.1 π.2,EReal.coe_le_coe_iff]
    let L := switchNPV S i π.1.L
    let R := switchNPV S i π.1.R
    have H := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hB⟩,π.2.2.2⟩).ne (hCB x hx π.1 π.2)
    change L.toReal ≤ (ENNReal.ofReal x+B+R).toReal at H
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hB.ne⟩) π.2.2.2.ne,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hB.ne,ENNReal.toReal_ofReal hx] at H
    change L.toReal-β*R.toReal ≤ _
    nlinarith [ENNReal.toReal_nonneg (a := R)]
  have hbot : ⊥ < switchOpt S β x i := by
    have h : switchValue S β i π₀ ≤ switchOpt S β x i := by
      exact le_iSup (fun π : {π : Policy Ω // switchAdmissible S i x π} =>
        switchValue S β i π.1) ⟨π₀,hπ₀ x hx⟩
    rw [he π₀ (hπ₀ x hx)] at h
    exact (EReal.bot_lt_coe _).trans_le h
  have hf : (V S β x i : EReal) = switchOpt S β x i :=
    EReal.coe_toReal (htop.trans_lt (EReal.coe_lt_top _)).ne hbot.ne'
  exact ⟨hf.symm,EReal.coe_le_coe_iff.mp (hf.trans_le htop),hFin⟩
