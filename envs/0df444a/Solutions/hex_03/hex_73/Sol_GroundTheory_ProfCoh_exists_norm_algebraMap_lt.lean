-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_norm_algebraMap_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:08.92334+00:00
-- url     : https://prove2.me/submissions/7f024859-be65-47f2-aba7-6809ddd6c525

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
attribute [local instance] nontriviallyNormedFieldAdicCompletion
namespace GroundTheory.ProfCoh
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    ∃ c : K.1, 0 < ‖algebraMap K.1 (v.adicCompletion K.1) c‖ ∧
      ‖algebraMap K.1 (v.adicCompletion K.1) c‖ < ε := by
  obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt (v.adicCompletion K.1) (half_pos hε)
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap K.1 v).exists_dist_lt x hx0
  rw [dist_eq_norm] at hc
  refine ⟨c, ?_, ?_⟩
  · have := norm_sub_norm_le x (x - algebraMap K.1 _ c)
    rw [sub_sub_cancel] at this
    linarith
  · have := norm_le_insert' (algebraMap K.1 (v.adicCompletion K.1) c) x
    rw [← norm_neg (algebraMap K.1 _ c - x), neg_sub] at this
    linarith
end GroundTheory.ProfCoh
