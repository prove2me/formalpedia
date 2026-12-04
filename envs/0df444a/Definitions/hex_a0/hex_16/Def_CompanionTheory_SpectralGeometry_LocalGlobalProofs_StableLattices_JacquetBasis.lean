-- Prove2me | Definitions.hex_a0.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetBasis
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetBasis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:47.468373+00:00
-- url     : https://prove2.me/theorems/a01685e7-4dd2-53f8-9640-35747bba020b
-- title:
--   Jacquet Basis
-- statement:
--   Definitions and structural lemmas for Jacquet Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetBasis.lean

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL GlobalTheory.SmGL
namespace GlobalTheory.CompanionTheory.GradEig
variable {n : ℕ}
end GlobalTheory.CompanionTheory.GradEig


