-- Prove2me | Definitions.hex_6b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbedding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:32.54683+00:00
-- url     : https://prove2.me/theorems/6b682d50-53ba-5aa0-a47a-d8e6166d9bdd
-- title:
--   Exists Uniformiser Norm Gap Padic Embedding
-- statement:
--   Definitions and structural lemmas for Exists Uniformiser Norm Gap Padic Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniformiserNormGapPadicEmbedding.lean

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifGap
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.GeoTie
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ_[p])
end GlobalTheory.UnifGap
end


