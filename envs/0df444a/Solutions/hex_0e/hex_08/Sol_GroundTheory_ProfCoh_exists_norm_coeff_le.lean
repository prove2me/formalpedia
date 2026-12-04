-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_norm_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:28.255887+00:00
-- url     : https://prove2.me/submissions/dc93cf70-519b-4296-b4eb-6b8cd580ac31

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable {L : Type*} [NormedField L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : L[X]) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i < a.natDegree, ‖a.coeff i‖ ≤ M := by
  refine ⟨1 + ∑ i ∈ Finset.range a.natDegree, ‖a.coeff i‖, ?_, fun i hi ↦ ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range a.natDegree, ‖a.coeff i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  · have := Finset.single_le_sum (f := fun j ↦ ‖a.coeff j‖) (fun j _ ↦ norm_nonneg _)
      (Finset.mem_range.2 hi)
    linarith
end GroundTheory.ProfCoh
