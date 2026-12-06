-- Prove2me | Definitions.hex_db.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerExistence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerExistence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:12:00.649204+00:00
-- url     : https://prove2.me/theorems/db3c1f5d-482f-5c0e-94a7-2a3644e94177
-- title:
--   Uniformizer Existence
-- statement:
--   Definitions and structural lemmas for Uniformizer Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerExistence.lean

import Mathlib
import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.LocalUnif
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.SiegelWeilU
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end GlobalTheory.CompanionTheory.LocalUnif
end


