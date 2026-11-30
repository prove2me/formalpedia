-- Prove2me | solution 1 for V7.randomizedFiniteHorizonImpossibility
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:19:57.716602+00:00
-- url     : https://prove2.me/submissions/501a7359-5027-425c-a0aa-1d6f9145a1bd

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Theorems.hex_c0.hex_a5.Thm_V7_Stage7StrictRandomizedExpected_hard_causalTrace_eq_affine_of_left
import Theorems.hex_7d.hex_6e.Thm_V7_Stage7StrictRandomizedExpected_hardSuccessEvent_measurable
import Theorems.hex_8d.hex_4a.Thm_V7_Stage7StrictRandomizedExpected_success_impossible_on_bounded_affine_event
import Theorems.hex_63.hex_a9.Thm_V7_Stage7StrictRandomizedExpected_probability_success_le_delta
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_e8.hex_1b.Thm_V7_Stage6StrictDeterministic_strictHardInstance
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
import Theorems.hex_80.hex_e6.Thm_V7_Stage7StrictRandomizedExpected_boundedDisplacementEvent_measurable
import Theorems.hex_5a.hex_3f.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_measurable
import Theorems.hex_0c.hex_74.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_runConsistent
import Theorems.hex_1c.hex_fb.Thm_V7_Stage7StrictRandomizedExpected_exists_deterministic_threshold
import Theorems.hex_6d.hex_f4.Thm_V7_Stage7StrictRandomizedExpected_finiteDisplacementBound_lt_iff
import Theorems.hex_bf.hex_f8.Thm_V7_Stage7StrictRandomizedExpected_finiteDisplacementBound_measurable
import Theorems.hex_fc.hex_e3.Thm_V7_Stage7StrictRandomizedExpected_strictAffineObserve_measurable
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open MeasureTheory
open V7
open Stage6StrictDeterministic Stage7StrictRandomizedExpected
namespace V7
theorem _root_.solution :
    RandomizedFiniteHorizonImpossibilityStatement := by
  intro p eps hp heps Ω _ μ _ method x0 hmethod N delta hN hdelta0 hdelta1
  let affineTraces : Ω → StrictTranscript :=
    causalTrace method x0 (strictAffineOracle eps x0) N
  have hx0 : ∀ ω, (method ω).x0 = x0 := fun ω => (hmethod ω).2
  have heqeps : ∀ ω, (method ω).eps = eps := fun ω => (hmethod ω).1
  have haffine_meas : Measurable affineTraces :=
    causalTrace_measurable method x0 (strictAffineOracle eps x0)
      (strictAffineObserve_measurable eps x0) N
  refine ⟨affineTraces, ?_, ?_⟩
  · intro ω
    exact ⟨causalTrace_length method x0 (strictAffineOracle eps x0) N ω,
      causalTrace_runConsistent method x0 (strictAffineOracle eps x0) hx0 N ω⟩
  · let M : Ω → ℝ := finiteDisplacementBound method x0
      (strictAffineOracle eps x0) N
    have hM : Measurable M := finiteDisplacementBound_measurable method x0
      (strictAffineOracle eps x0) (strictAffineObserve_measurable eps x0) N
    obtain ⟨H, hH, hmass⟩ :=
      exists_deterministic_threshold μ M hM hdelta0 hdelta1
    have hmassGood : ENNReal.ofReal (1 - delta) ≤ μ {ω |
        (∀ obs ∈ affineTraces ω, obs.point 0 - x0 0 < H) ∧
        (method ω).output N (affineTraces ω) 0 - x0 0 < H} := by
      have hset : {ω | M ω < H} = {ω |
          (∀ obs ∈ affineTraces ω, obs.point 0 - x0 0 < H) ∧
          (method ω).output N (affineTraces ω) 0 - x0 0 < H} := by
        ext ω
        change finiteDisplacementBound method x0 (strictAffineOracle eps x0) N ω < H ↔ _
        exact finiteDisplacementBound_lt_iff method x0
          (strictAffineOracle eps x0) N ω hH
      rwa [hset] at hmass
    let oracle := hardOracle eps x0 H
    let hardTraces : Ω → StrictTranscript := causalTrace method x0 oracle N
    refine ⟨H, (2 * eps) / H, 2 * H, oracle, hardMinimizer x0 H,
      strictHardInstance eps x0 H heps hH, hardTraces, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      exact ⟨causalTrace_length method x0 oracle N ω,
        causalTrace_runConsistent method x0 oracle hx0 N ω⟩
    · exact boundedDisplacementEvent_measurable method x0
        (strictAffineOracle eps x0) (strictAffineObserve_measurable eps x0) N hH
    · exact hardSuccessEvent_measurable method x0 eps H heqeps N
    · exact hmassGood
    · intro ω hgood
      exact hard_causalTrace_eq_affine_of_left method eps H x0 ω N hgood.1
    · refine probability_success_le_delta μ
        (boundedDisplacementEvent_measurable method x0
          (strictAffineOracle eps x0) (strictAffineObserve_measurable eps x0) N hH)
        ?_ hdelta0 hdelta1 hmassGood
      intro ω hsuccess
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
      intro hgood
      exact success_impossible_on_bounded_affine_event method x0 eps H heps heqeps hx0 N ω
        hgood (by simpa [oracle, hardTraces] using hsuccess)
end V7
