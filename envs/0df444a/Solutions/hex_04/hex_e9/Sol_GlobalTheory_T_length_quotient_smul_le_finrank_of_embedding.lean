-- Prove2me | solution 1 for GlobalTheory.T.length_quotient_smul_le_finrank_of_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:12:39.049898+00:00
-- url     : https://prove2.me/submissions/a6786984-45f1-4bb1-bc99-df72e06568ee

import Mathlib
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulLeFinrankOfEmbedding
import Mathlib
import Definitions.hex_22.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulLeFinrankOfEmbeddingStatement
import Theorems.hex_84.hex_49.Thm_GlobalTheory_length_quotient_smul_range_le_finrank_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K] (W M : Type) [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W] [FiniteDimensional K W] [AddCommGroup M] [Module O M] (f : M →ₗ[O] W), Function.Injective f → ∀ a : O, Module.length O (M ⧸ LinearMap.range (a • (LinearMap.id : M →ₗ[O] M))) ≤ (Module.finrank K W : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by
  first | exact @GlobalTheory.length_quotient_smul_range_le_finrank_mul | exact GlobalTheory.length_quotient_smul_range_le_finrank_mul | (intros; apply GlobalTheory.length_quotient_smul_range_le_finrank_mul <;> assumption)
end _root_.GlobalTheory.T
