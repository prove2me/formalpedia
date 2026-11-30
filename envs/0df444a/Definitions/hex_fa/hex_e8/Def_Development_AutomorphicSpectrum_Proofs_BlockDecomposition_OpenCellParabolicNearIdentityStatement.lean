-- Prove2me | Definitions.hex_fa.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentityStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:39:39.45124+00:00
-- url     : https://prove2.me/theorems/fae86bdc-d8dc-5070-ab89-b7c9b39cdd57
-- title:
--   Open Cell Parabolic Near Identity Statement
-- statement:
--   Definitions and structural lemmas for Open Cell Parabolic Near Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellParabolicNearIdentityStatement.lean

import Mathlib
import Definitions.hex_ce.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentity
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO Topology
open scoped TensorProduct


