-- Prove2me | Definitions.hex_a2.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExhaustion
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExhaustion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:38:02.142384+00:00
-- url     : https://prove2.me/theorems/a24490a7-ee7b-5f26-bcbf-6a4aace432b6
-- title:
--   Level Exhaustion
-- statement:
--   Definitions and structural lemmas for Level Exhaustion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelExhaustion.lean

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.GunrExhaust
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.CompanionTheory.GunrExhaust
end


