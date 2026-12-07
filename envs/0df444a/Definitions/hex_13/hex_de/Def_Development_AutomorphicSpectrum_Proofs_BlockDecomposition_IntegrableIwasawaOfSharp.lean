-- Prove2me | Definitions.hex_13.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaOfSharp
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaOfSharp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:09.041082+00:00
-- url     : https://prove2.me/theorems/13de46d7-ebf1-55be-8441-ad710e4f197e
-- title:
--   Integrable Iwasawa Of Sharp
-- statement:
--   Definitions and structural lemmas for Integrable Iwasawa Of Sharp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaOfSharp.lean

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_7b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightReal
import Theorems.hex_b0.hex_2a.Thm_GlobalTheory_CompanionTheory_RealTateConv_measurableEmbedding_units_val
import Theorems.hex_71.hex_eb.Thm_GlobalTheory_CompanionTheory_RealTateConv_range_units_val
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Set Filter Ad3 Ad3.K Ad3.K.LC
namespace GlobalTheory.CompanionTheory.DualZetaC
theorem range_units_val : Set.range (Units.val : ℂˣ → ℂ) = {0}ᶜ := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact u.ne_zero
  · intro h
    exact ⟨Units.mk0 x h, rfl⟩
theorem measurableEmbedding_units_val : MeasurableEmbedding (Units.val : ℂˣ → ℂ) := by
  refine ⟨Units.val_injective, comap_measurable _, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Set.image_preimage_eq_inter_range, range_units_val]
  exact ht.inter (measurableSet_singleton 0).compl
theorem map_val_mulC : Measure.map (Units.val : ℂˣ → ℂ) mulC =
    volume.withDensity fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)⁻¹ := by
  rw [mulC, measurableEmbedding_units_val.map_comap, range_units_val]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))
instance sigmaFinite_mulC : SigmaFinite mulC := by
  have h : SigmaFinite (Measure.map (Units.val : ℂˣ → ℂ) mulC) := by
    rw [map_val_mulC]
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun x => ENNReal.ofReal_ne_top)
  exact SigmaFinite.of_map _ measurableEmbedding_units_val.measurable.aemeasurable h
end GlobalTheory.CompanionTheory.DualZetaC


