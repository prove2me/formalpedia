-- Prove2me | solution 1 for UnitaryProducts.PaperProof.ex_unit_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:29.277489+00:00
-- url     : https://prove2.me/submissions/6cdf77dd-aac1-4a39-9f0b-84e9c1d9b3ba

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Theorems.hex_c2.hex_dc.Thm_UnitaryProducts_PaperProof_sharp_example_computation
public import Theorems.hex_5a.hex_29.Thm_UnitaryProducts_PaperProof_sharp_corrected_error_asymptotic
public import Theorems.hex_0d.hex_8c.Thm_UnitaryProducts_PaperProof_sharp_uncorrected_error_limit
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_3f.hex_0d.Thm_UnitaryProducts_Paper_hasSpectralWidth_iff
public import Theorems.hex_97.hex_48.Thm_UnitaryProducts_Paper_roundedEvolution_endpoint
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℕ) (hT : 2 ≤ T) :
    let H := sharpFamily
    IsTimeDepHamiltonian H ∧
    HasLipschitzDerivative H (derivWithin H (Icc (0 : ℝ) 1)) 2 ∧
    HasSampleWidth H T 2 ∧
    ‖roundedEvolution H T T - evolution H T T‖ = 2 * Real.sin (1 / (12 * T)) ∧
    ‖(unitProduct H T).1 - evolution H T T‖ = 2 * Real.sin (1 / 4 - 1 / (12 * T)) ∧
    Asymptotics.IsEquivalent atTop
      (fun N : ℕ ↦ 2 * Real.sin (1 / (12 * (N : ℝ))))
      (fun N : ℕ ↦ 1 / (6 * (N : ℝ))) ∧
    Tendsto (fun N : ℕ ↦ 2 * Real.sin (1 / 4 - 1 / (12 * (N : ℝ))))
      atTop (𝓝 (2 * Real.sin (1 / 4))) := by
  intro H
  obtain ⟨hh, hc, _, hl, hw, _, herr⟩ := sharp_example_computation T (by omega)
  have ht : 0 < T := by omega
  have hU := evolution_spec (Nat.cast_pos.mpr ht) hh
    (UnitaryProducts.Prose.regulated_of_continuousOn hc.continuousOn)
  have he := herr _ hU
  refine ⟨hh, ⟨fun s hs ↦ (hc.differentiableOn (by norm_num) s hs).hasDerivWithinAt, hl⟩,
    ?_, ?_, he.2.2.2.2.2, sharp_corrected_error_asymptotic, sharp_uncorrected_error_limit⟩
  · intro j hj
    exact (hasSpectralWidth_iff (hh _ (walkCubic_sample hj))).2
      (hw j hj (hh _ (walkCubic_sample hj)))
  · rw [roundedEvolution_endpoint ht hh]
    exact he.2.2.2.2.1
end UnitaryProducts.PaperProof
