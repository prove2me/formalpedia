-- Prove2me | Definitions.hex_74.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparatingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparatingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:30:08.142656+00:00
-- url     : https://prove2.me/theorems/74139c0f-1356-5f96-b5e5-1c2e847a451c
-- title:
--   Exists Primitive Idempotents Separating Statement
-- statement:
--   Definitions and structural lemmas for Exists Primitive Idempotents Separating Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveIdempotentsSeparatingStatement.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparating
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise


