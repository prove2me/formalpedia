-- Prove2me | Definitions.hex_bc.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecompositionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T17:20:58.083454+00:00
-- url     : https://prove2.me/theorems/bcdd4ac5-6fe9-58f8-a588-cebe0aa89742
-- title:
--   Idempotent Lattice Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Idempotent Lattice Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLatticeDecompositionStatement.lean

import Mathlib
import Definitions.hex_fb.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecomposition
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


