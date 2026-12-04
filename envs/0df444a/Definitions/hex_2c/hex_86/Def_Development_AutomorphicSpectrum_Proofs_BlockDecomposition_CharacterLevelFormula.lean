-- Prove2me | Definitions.hex_2c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterLevelFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterLevelFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T17:37:38.309054+00:00
-- url     : https://prove2.me/theorems/2c86f86e-53de-5000-814e-12a665e44521
-- title:
--   Character Level Formula
-- statement:
--   Definitions and structural lemmas for Character Level Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterLevelFormula.lean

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
namespace GlobalTheory.CompanionTheory.GunrLev
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
end GlobalTheory.CompanionTheory.GunrLev
end


