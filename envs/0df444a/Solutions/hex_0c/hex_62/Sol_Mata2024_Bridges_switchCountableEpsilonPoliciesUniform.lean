-- Prove2me | solution 1 for Mata2024.Bridges.switchCountableEpsilonPoliciesUniform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:38.351774+00:00
-- url     : https://prove2.me/submissions/12f89015-845e-4d71-8be4-6bf73faacfbd

import Theorems.hex_79.hex_33.Thm_Mata2024_Bridges_uniformEpsilonPolicyInjection
import Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
import Theorems.hex_f9.hex_25.Thm_Mata2024_Bridges_switchOptimalValueSlopes
import Theorems.hex_6f.hex_b2.Thm_Mata2024_Bridges_switchAdmissibleStartingShift
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (ε : ℝ) (hε : 0 < ε) :
    let δ := ε/(2*β)
    let grid (n : ℕ) := (n:ℝ)*δ
    let pick (x : ℝ) := Nat.ceil (max x 0/δ)
    Measurable pick ∧
    ∃ π : ℕ → Policy Ω, (∀ n, switchAdmissible S i (grid n) (π n)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n, switchNPV S i (π n).R ≤ ENNReal.ofReal C) ∧
      ∀ x : ℝ, let ρ : Policy Ω := ⟨(π (pick x)).L,
        fun t ω => (π (pick x)).R t ω+(grid (pick x)-x)⟩
      switchAdmissible S i x ρ ∧ (affineExtend β (V S β) x i-ε : EReal) ≤ switchValue S β i ρ := by
  dsimp only
  let δ := ε/(2*β)
  let grid (n : ℕ) := (n:ℝ)*δ
  let pick (x : ℝ) := Nat.ceil (max x 0/δ)
  have hβ₀ : 0 < β := by linarith
  have hd : 0 < δ := div_pos hε (by positivity)
  have hp : Measurable pick := Nat.measurable_ceil.comp ((measurable_id.max measurable_const).div_const δ)
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.1.2.2.1 i).2.1
  obtain ⟨_,hFin⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ i
  have hπ (n : ℕ) : ∃ π : Policy Ω, switchAdmissible S i (grid n) π ∧
      ((V S β (grid n) i-ε/2:ℝ) : EReal) < switchValue S β i π := by
    have H : ((V S β (grid n) i-ε/2:ℝ) : EReal) < switchOpt S β (grid n) i := by
      rw [(hFin _ (mul_nonneg (Nat.cast_nonneg _) hd.le)).1,EReal.coe_lt_coe_iff]
      linarith
    unfold switchOpt at H
    obtain ⟨u,hu⟩ := lt_iSup_iff.mp H
    exact ⟨u.1,u.2,hu⟩
  choose π hAdm hClose using hπ
  have hUniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, switchNPV S i (π n).R ≤ ENNReal.ofReal C := by
    obtain ⟨C,hC,H⟩ := Mata2024.Bridges.uniformEpsilonPolicyInjection S hS β hβ i (ε/2)
    exact ⟨C,hC,fun n => H (grid n) (mul_nonneg (Nat.cast_nonneg _) hd.le) (π n) (hAdm n) (hClose n).le⟩
  refine ⟨hp,π,hAdm,hUniform,?_⟩
  intro x
  let y := max x 0
  have hy : 0 ≤ y := le_max_right _ _
  have hxy : x ≤ y := le_max_left _ _
  let u := grid (pick x)
  let ρ : Policy Ω := ⟨(π (pick x)).L,fun t ω => (π (pick x)).R t ω+(u-x)⟩
  have hyu : y ≤ u := by
    have H := Nat.le_ceil (y/δ)
    exact (div_le_iff₀ hd).mp H
  have hxu : x ≤ u := hxy.trans hyu
  have hu : u-y < δ := by
    have H := Nat.ceil_lt_add_one ((div_nonneg hy hd.le) : 0 ≤ y/δ)
    have H' := (lt_div_iff₀ hd).mp (show (pick x:ℝ) < (y+δ)/δ from by
      rw [add_div,div_self hd.ne']
      exact H)
    dsimp [u,grid]
    linarith
  have h0 : 0 ≤ u-x := sub_nonneg.mpr hxu
  have hC : β*(u-y) ≤ ε/2 := by
    have he : β*δ = ε/2 := by unfold δ; field_simp [hβ₀.ne']
    exact (mul_le_mul_of_nonneg_left hu.le hβ₀.le).trans_eq he
  have hs := (Mata2024.Bridges.switchAdmissibleStartingShift S i x u hxu).2 _ (hAdm (pick x))
  have hcf := (hFin u (hy.trans hyu)).2.2 _ (hAdm (pick x))
  have hrf := (hAdm (pick x)).2.2
  have hm := Mata2024.Bridges.switchOptimalValueSlopes S hS β hβ i y u hy hyu
  refine ⟨hs.1,?_⟩
  have hR : switchNPV S i ρ.R = switchNPV S i (π (pick x)).R + ENNReal.ofReal (u-x) := hs.2
  have hOld := hClose (pick x)
  unfold switchValue at hOld ⊢
  change _ ≤ (switchNPV S i (π (pick x)).L : EReal) - (β:EReal)*(switchNPV S i ρ.R : EReal)
  rw [hR,← EReal.coe_ennreal_toReal hcf.ne,
    ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨hrf.ne,ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add hrf.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h0,
    ← EReal.coe_mul]
  have hOld' : V S β u i - ε/2 <
      (switchNPV S i (π (pick x)).L).toReal - β*(switchNPV S i (π (pick x)).R).toReal := by
    apply EReal.coe_lt_coe_iff.mp
    have H := hOld
    rw [← EReal.coe_ennreal_toReal hcf.ne,← EReal.coe_ennreal_toReal hrf.ne] at H
    exact H
  have hv : affineExtend β (V S β) x i = V S β y i+β*(x-y) := by
    by_cases h : x ≤ 0
    · simp [y,affineExtend,h,add_comm]
    · simp [y,affineExtend,h,max_eq_left (le_of_not_ge h)]
  have he : β*(u-x) = β*(u-y)-β*(x-y) := by ring
  have H : affineExtend β (V S β) x i - ε ≤ (switchNPV S i (π (pick x)).L).toReal -
      β*((switchNPV S i (π (pick x)).R).toReal + (u-x)) := by rw [hv]; linarith [hm.1]
  simpa only [EReal.coe_sub] using (EReal.coe_le_coe_iff.mpr H)
