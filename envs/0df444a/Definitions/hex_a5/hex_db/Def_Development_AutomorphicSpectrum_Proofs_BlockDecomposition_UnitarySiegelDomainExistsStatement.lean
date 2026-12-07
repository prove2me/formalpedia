-- Prove2me | Definitions.hex_a5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExistsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:29:09.627484+00:00
-- url     : https://prove2.me/theorems/a5db7595-4b85-5582-9040-820a25b66c8e
-- title:
--   Unitary Siegel Domain Exists Statement
-- statement:
--   Definitions and structural lemmas for Unitary Siegel Domain Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExistsStatement.lean

import Mathlib
import Definitions.hex_c3.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExists
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


