-- Prove2me | solution 1 for Mata2024.Bridges.switchPolicyFirstLegCountableLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:00.121812+00:00
-- url     : https://prove2.me/submissions/3ae77de7-e885-4f65-8b47-e56f35a7f91d

import Theorems.hex_96.hex_8f.Thm_Mata2024_Bridges_switchPolicyFirstLegSections
import Theorems.hex_4b.hex_e4.Thm_Mata2024_Bridges_switchFirstLegObservation
import Theorems.hex_f0.hex_43.Thm_Mata2024_Bridges_switchFirstPrefixEventTransfer
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω E D : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [Countable D] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (π : Policy Ω) (hp : switchAdmissible S i x π)
    (d : D → ℝ≥0) :
    ∃ L R : ℝ≥0→(ℝ≥0→ℝ)→ℝ, (∀ t, Measurable (L t)) ∧ (∀ t, Measurable (R t)) ∧
      Adapted (S.Fsingle i) (fun t ω => L t (fun s => (S.single i).X s ω)) ∧
      Adapted (S.Fsingle i) (fun t ω => R t (fun s => (S.single i).X s ω)) ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ k, d k < S.hold 0 ω →
        π.L (d k) ω = L (d k) (S.driver (0,i) ω) ∧ π.R (d k) ω = R (d k) (S.driver (0,i) ω)) ∧
      (∀ᵐ ω ∂S.Psingle i,
        let X (s : ℝ≥0) := (S.single i).X s ω
        (∀ k l, d k ≤ d l → L (d k) X ≤ L (d l) X ∧ R (d k) X ≤ R (d l) X) ∧
        ∀ k, 0 ≤ L (d k) X ∧ 0 ≤ R (d k) X ∧ 0 ≤ x + X (d k)-L (d k) X+R (d k) X) := by
  obtain ⟨L,hmL,hAdaptL,hL⟩ :=
    Mata2024.Bridges.switchPolicyFirstLegSections S hS i π.L hp.1.1
  obtain ⟨R,hmR,hAdaptR,hR⟩ :=
    Mata2024.Bridges.switchPolicyFirstLegSections S hS i π.R hp.1.2.1
  let ΩP := ℝ≥0 → ℝ
  have hh (k : D) : ∀ᵐ ω ∂S.Pmap i, d k < S.hold 0 ω →
      π.L (d k) ω = L (d k) (S.driver (0,i) ω) ∧ π.R (d k) ω = R (d k) (S.driver (0,i) ω) := by
    filter_upwards [hL (d k),hR (d k)] with ω hL hR ht
    exact ⟨hL ht,hR ht⟩
  have hm (k l : D) : ∀ᵐ ω ∂S.Psingle i,
      d k ≤ d l → L (d k) (fun s => (S.single i).X s ω) ≤ L (d l) (fun s => (S.single i).X s ω) ∧
        R (d k) (fun s => (S.single i).X s ω) ≤ R (d l) (fun s => (S.single i).X s ω) := by
    by_cases h : d k ≤ d l
    · let G : Set ΩP := {Y | L (d k) Y ≤ L (d l) Y ∧ R (d k) Y ≤ R (d l) Y}
      have hmG : MeasurableSet G := (measurableSet_le (hmL _) (hmL _)).inter (measurableSet_le (hmR _) (hmR _))
      have ht : ∀ᵐ ω ∂S.Pmap i, d l < S.hold 0 ω → S.driver (0,i) ω ∈ G := by
        filter_upwards [hh k,hh l,hp.1.2.2] with ω ha hb hP ht
        have hK := ha (h.trans_lt ht)
        have hL := hb ht
        change L (d k) (S.driver (0,i) ω) ≤ L (d l) (S.driver (0,i) ω) ∧
          R (d k) (S.driver (0,i) ω) ≤ R (d l) (S.driver (0,i) ω)
        rw [← hK.1,← hK.2,← hL.1,← hL.2]
        exact ⟨hP.1 h,hP.2.1 h⟩
      exact (Mata2024.Bridges.switchFirstPrefixEventTransfer S hS i (d l) G hmG ht).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hw => (h hw).elim)
  have hn (k : D) : ∀ᵐ ω ∂S.Psingle i,
      let Y (s : ℝ≥0) := (S.single i).X s ω
      0 ≤ L (d k) Y ∧ 0 ≤ R (d k) Y ∧ 0 ≤ x+Y (d k)-L (d k) Y+R (d k) Y := by
    let G : Set ΩP := {Y | 0 ≤ L (d k) Y ∧ 0 ≤ R (d k) Y ∧ 0 ≤ x+Y (d k)-L (d k) Y+R (d k) Y}
    have hmG : MeasurableSet G := (measurableSet_le measurable_const (hmL _)).inter
      ((measurableSet_le measurable_const (hmR _)).inter (measurableSet_le measurable_const
        (((measurable_const.add (measurable_pi_apply (d k))).sub (hmL _)).add (hmR _))))
    have ht : ∀ᵐ ω ∂S.Pmap i, d k < S.hold 0 ω → S.driver (0,i) ω ∈ G := by
      filter_upwards [hh k,hp.1.2.2,hp.2.1,Mata2024.Bridges.switchFirstLegObservation S hS i] with ω ha hP hU hX ht
      have h := ha ht
      have H : S.X (d k) ω = S.driver (0,i) ω (d k) := congrArg Prod.fst (hX (d k) ht)
      change 0 ≤ L (d k) (S.driver (0,i) ω) ∧ 0 ≤ R (d k) (S.driver (0,i) ω) ∧
        0 ≤ x+(S.driver (0,i) ω) (d k)-L (d k) (S.driver (0,i) ω)+R (d k) (S.driver (0,i) ω)
      rw [← h.1,← h.2,← H]
      exact ⟨hP.2.2.1.trans (hP.1 bot_le),hP.2.2.2.1.trans (hP.2.1 bot_le),hU (d k)⟩
    exact Mata2024.Bridges.switchFirstPrefixEventTransfer S hS i (d k) G hmG ht
  refine ⟨L,R,hmL,hmR,hAdaptL,hAdaptR,ae_all_iff.mpr hh,?_⟩
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (hm k)),ae_all_iff.mpr hn] with ω hM hN
  exact ⟨hM,hN⟩
