-- Prove2me | solution 1 for HlawkaSchatten.Threshold.uniform_scalar_budget_to_048
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T20:28:27.378743+00:00
-- url     : https://prove2.me/submissions/f1f83ad2-4fce-4615-ad9a-022ee5f24adc

import Definitions.hex_58.hex_0a.Def_HlawkaCombinedRay01
import Definitions.hex_16.hex_39.Def_HlawkaCombinedRay02
import Definitions.hex_b7.hex_3e.Def_HlawkaCombinedRay05
import Definitions.hex_bf.hex_9a.Def_HlawkaCombinedRay10
import Definitions.hex_9e.hex_55.Def_HlawkaCombinedRay13
import Definitions.hex_44.hex_32.Def_HlawkaCombinedRay30

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

open HlawkaSchatten.Threshold
open scoped BigOperators

private theorem boxEarlyBase {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (29/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (8/25:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (3/50:ℝ) ≤ w 3) (h3r : w 3 ≤ (3/20:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonEarlyBase.low i:ℝ))
      (fun i => (HlawkaCommonEarlyBase.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((29/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((8/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((3/50:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((3/20:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonEarlyBase.budget bounds w inside

private theorem boxEarlyCrown {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (31/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (8/25:ℝ))
    (h1l : (3/10:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (3/20:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonEarlyCrown.low i:ℝ))
      (fun i => (HlawkaCommonEarlyCrown.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((31/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((8/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((3/10:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((3/20:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonEarlyCrown.budget bounds w inside

private theorem boxHighLowL {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (29/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/50:ℝ) ≤ w 3) (h3r : w 3 ≤ (9/100:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonHighLowL.low i:ℝ))
      (fun i => (HlawkaCommonHighLowL.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((29/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/50:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((9/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonHighLowL.budget bounds w inside

private theorem boxUpperL {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonUpperL.low i:ℝ))
      (fun i => (HlawkaCommonUpperL.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonUpperL.budget bounds w inside

private theorem boxCompact {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (39/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonCompact.low i:ℝ))
      (fun i => (HlawkaCommonCompact.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((39/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/100:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonCompact.budget bounds w inside

private theorem boxRight {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (39/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonRight.low i:ℝ))
      (fun i => (HlawkaCommonRight.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((39/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/100:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonRight.budget bounds w inside

private theorem boxSecondR {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonSecondR.low i:ℝ))
      (fun i => (HlawkaCommonSecondR.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonSecondR.budget bounds w inside

private theorem boxLowRB0 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (227/1200:ℝ))
    (h3l : (7/300:ℝ) ≤ w 3) (h3r : w 3 ≤ (9/100:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonLowRB0.low i:ℝ))
      (fun i => (HlawkaCommonLowRB0.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((227/1200:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((7/300:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((9/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonLowRB0.budget bounds w inside

private theorem boxLowRB1 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (227/1200:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (7/300:ℝ) ≤ w 3) (h3r : w 3 ≤ (9/100:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonLowRB1.low i:ℝ))
      (fun i => (HlawkaCommonLowRB1.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((227/1200:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((7/300:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((9/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonLowRB1.budget bounds w inside

private theorem boxRight1 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (23/50:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (7/200:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonRight1.low i:ℝ))
      (fun i => (HlawkaCommonRight1.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((43/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((23/50:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((7/200:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonRight1.budget bounds w inside

private theorem boxRight2 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (23/50:ℝ) ≤ w 0) (h0r : w 0 ≤ (49/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (7/200:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonRight2.low i:ℝ))
      (fun i => (HlawkaCommonRight2.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((23/50:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((49/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((7/200:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonRight2.budget bounds w inside

private theorem boxThin1 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (23/50:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/75:ℝ) ≤ w 3) (h3r : w 3 ≤ (7/200:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonThin1.low i:ℝ))
      (fun i => (HlawkaCommonThin1.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((43/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((23/50:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/75:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((7/200:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonThin1.budget bounds w inside

private theorem boxThin2B0 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (23/50:ℝ) ≤ w 0) (h0r : w 0 ≤ (12/25:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (43/300:ℝ))
    (h3l : (1/150:ℝ) ≤ w 3) (h3r : w 3 ≤ (7/200:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonThin2B0.low i:ℝ))
      (fun i => (HlawkaCommonThin2B0.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((23/50:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((12/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((43/300:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/150:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((7/200:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonThin2B0.budget bounds w inside

private theorem boxThin2B1 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (23/50:ℝ) ≤ w 0) (h0r : w 0 ≤ (12/25:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (43/300:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/150:ℝ) ≤ w 3) (h3r : w 3 ≤ (7/200:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonThin2B1.low i:ℝ))
      (fun i => (HlawkaCommonThin2B1.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((23/50:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((12/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((43/300:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/150:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((7/200:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonThin2B1.budget bounds w inside

theorem solution {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (low : 29/100 ≤ w 0) (cap : w 0 ≤ 12/25)
    (floor : (1-2*w 0)/6 ≤ w 3)
    (spread : 8/25 ≤ w 0 ∨ w 3 ≤ 3/20 ∨ 31/50 ≤ w 0+w 1) :
    ScalarBudget q w 1 := by
  have h10 : w 1 ≤ w 0 := order (by decide)
  have h21 : w 2 ≤ w 1 := order (by decide)
  have h32 : w 3 ≤ w 2 := order (by decide)
  have sum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using total
  have quarter : w 3 ≤ 1/4 := by linarith only [sum,h10,h21,h32]
  have y : w 1 ≤ 1/2 := by linarith only [h10,cap]
  have z : w 2 ≤ 1/2 := h21.trans y
  have pos : 0 ≤ w 2 := by linarith only [floor,cap,h32]
  have posY := pos.trans h21
  rcases lt_or_ge (w 0) (8/25) with early | main
  · rcases le_total (w 3) (3/20) with thin | thick
    · exact boxEarlyBase band w order total low early.le posY y pos z
        (by linarith only [floor,early]) thin
    rcases spread with large | short | tall
    · exact (early.not_ge large).elim
    · exact boxEarlyBase band w order total low early.le posY y pos z
        (by linarith only [floor,early]) short
    · exact boxEarlyCrown band w order total (by linarith only [tall,h10]) early.le
        (by linarith only [tall,early]) y pos z thick quarter
  rcases le_total (w 0) (43/100) with small | large
  · rcases le_total (w 3) (9/100) with thin | thick
    · rcases le_total (w 0) (9/25) with left | right
      · exact boxHighLowL band w order total low left posY y pos z
          (by linarith only [floor,left]) thin
      rcases le_total (w 2) (227/1200) with below | above
      · exact boxLowRB0 band w order total right small posY y pos below
          (by linarith only [floor,small]) thin
      · exact boxLowRB1 band w order total right small posY y above z
          (by linarith only [floor,small]) thin
    rcases le_total (w 1) (29/100) with short | tall
    · rcases le_total (w 0) (39/100) with left | right
      · exact boxCompact band w order total main left posY short pos z thick quarter
      · exact boxRight band w order total right small posY short pos z thick quarter
    · rcases le_total (w 0) (9/25) with left | right
      · exact boxUpperL band w order total main left tall y pos z thick quarter
      · exact boxSecondR band w order total right small tall y pos z thick quarter
  rcases le_total (w 3) (7/200) with thin | thick
  · rcases le_total (w 0) (23/50) with left | right
    · exact boxThin1 band w order total large left posY y pos z
        (by linarith only [floor,left]) thin
    rcases le_total (w 2) (43/300) with below | above
    · exact boxThin2B0 band w order total right cap posY y pos below
        (by linarith only [floor,cap]) thin
    · exact boxThin2B1 band w order total right cap posY y above z
        (by linarith only [floor,cap]) thin
  · rcases le_total (w 0) (23/50) with left | right
    · exact boxRight1 band w order total large left posY y pos z thick quarter
    · exact boxRight2 band w order total right (by linarith only [cap])
        posY y pos z thick quarter

#print axioms solution
