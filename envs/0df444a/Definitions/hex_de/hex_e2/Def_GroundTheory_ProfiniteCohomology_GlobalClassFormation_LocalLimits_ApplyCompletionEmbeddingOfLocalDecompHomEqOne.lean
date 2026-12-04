-- Prove2me | Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:13.620586+00:00
-- url     : https://prove2.me/theorems/dee2d709-4755-5f53-ac58-d3252d1222db
-- title:
--   Apply Completion Embedding Of Local Decomp Hom Eq One
-- statement:
--   Definitions and structural lemmas for Apply Completion Embedding Of Local Decomp Hom Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_normalizedAbv_apply
import Theorems.hex_16.hex_d0.Thm_GroundTheory_Global_normalizedAbv_of_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
section Surjective
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
end Surjective
section Generic
variable {L : Type*} [NormedField L]
end Generic
section Krasner
abbrev nontriviallyNormedFieldAdicCompletion :
    NontriviallyNormedField (v.adicCompletion K.1) where
  __ := (inferInstance : NormedField (v.adicCompletion K.1))
  non_trivial := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K.1)
    have h := normalizedAbv_of_irreducible v hϖ
    rw [normalizedAbv_apply] at h
    refine ⟨(ϖ : v.adicCompletion K.1)⁻¹, ?_⟩
    rw [norm_inv, h, inv_inv]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
attribute [local instance] nontriviallyNormedFieldAdicCompletion
end Krasner
end
end GroundTheory.ProfCoh


