-- Prove2me | solution 1 for SubtractionSolitonCore.executable_four_phase_witnesses_k3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:57:41.110913+00:00
-- url     : https://prove2.me/submissions/a77a286d-9b5a-43b4-ab1b-35932a9f0a15

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_a7.hex_73.Thm_SubtractionSolitonCore_validSg3Prefix_sound

open SubtractionSolitonCore

theorem solution :
    (validSg3Prefix 6 14 wPhase1 58 = true ∧ checkTabPeriod wPhase1 38 5 14 = true) ∧
    (sg3 6 14 37 = 3 ∧ sg3 6 14 42 = 1 ∧ sg3 6 14 36 = 2 ∧ sg3 6 14 41 = 0) ∧
    (validSg3Prefix 6 19 wPhase2 45 = true ∧ checkTabPeriod wPhase2 0 25 19 = true) ∧
    (validSg3Prefix 6 29 wPhase3 37 = true ∧ checkTabPeriod wPhase3 0 7 29 = true) ∧
    (sg3 6 39 39 = 2 ∧ sg3 6 39 40 = 0 ∧ sg3 6 39 41 = 1 ∧
     sg3 6 39 42 = 0 ∧ sg3 6 39 43 = 1 ∧ sg3 6 39 44 = 0) := by
  have hp1 : validSg3Prefix 6 14 wPhase1 58 = true := by decide
  have hc1 : checkTabPeriod wPhase1 38 5 14 = true := by decide
  have hp2 : validSg3Prefix 6 19 wPhase2 45 = true := by decide
  have hc2 : checkTabPeriod wPhase2 0 25 19 = true := by decide
  have hp3 : validSg3Prefix 6 29 wPhase3 37 = true := by decide
  have hc3 : checkTabPeriod wPhase3 0 7 29 = true := by decide
  have hp4 : validSg3Prefix 6 39 wPhase4 45 = true := by decide
  have hs1 := validSg3Prefix_sound 6 14 wPhase1 58 hp1
  have hs4 := validSg3Prefix_sound 6 39 wPhase4 45 hp4
  refine ⟨⟨hp1, hc1⟩, ?_, ⟨hp2, hc2⟩, ⟨hp3, hc3⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hs1 37 (by omega)]; decide
    · rw [← hs1 42 (by omega)]; decide
    · rw [← hs1 36 (by omega)]; decide
    · rw [← hs1 41 (by omega)]; decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hs4 39 (by omega)]; decide
    · rw [← hs4 40 (by omega)]; decide
    · rw [← hs4 41 (by omega)]; decide
    · rw [← hs4 42 (by omega)]; decide
    · rw [← hs4 43 (by omega)]; decide
    · rw [← hs4 44 (by omega)]; decide
