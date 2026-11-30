-- Prove2me | Definitions.hex_42.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:30:17.120766+00:00
-- url     : https://prove2.me/theorems/42ed1772-8844-4f89-bb7d-665d9c5cb186
-- title:
--   Exists Commuting Projection Image
-- statement:
--   Definitions and structural lemmas for Exists Commuting Projection Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsCommutingProjectionImage.lean

import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section HidaSetting
variable {ε : Fin n → Bool} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
  {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] {EN : Fin n → Fin n → Module.End ℂ N}
  {φ : (Fin n → M) →ₗ[ℂ] N} {θ : ℝ}
end HidaSetting
section Gen
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {N : Type*} [AddCommGroup N] [Module ℂ N] {EN : Fin n → Fin n → Module.End ℂ N}
end Gen
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


