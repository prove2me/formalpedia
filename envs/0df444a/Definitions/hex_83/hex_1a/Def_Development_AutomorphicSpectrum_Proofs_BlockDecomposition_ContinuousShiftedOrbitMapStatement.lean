-- Prove2me | Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMapStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMapStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:45.744133+00:00
-- url     : https://prove2.me/theorems/831af4f7-4716-5588-8ae0-5ef6d19eef00
-- title:
--   Continuous Shifted Orbit Map Statement
-- statement:
--   Definitions and structural lemmas for Continuous Shifted Orbit Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousShiftedOrbitMapStatement.lean

import Mathlib
import Definitions.hex_f7.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMap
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


