-- Prove2me | Definitions.hex_53.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormSiegelBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormSiegelBoundStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T06:27:23.896473+00:00
-- url     : https://prove2.me/theorems/533050b3-0618-56ca-964e-3b4b3661d5cd
-- title:
--   Cusp Form Siegel Bound Statement
-- statement:
--   Definitions and structural lemmas for Cusp Form Siegel Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormSiegelBoundStatement.lean

import Mathlib
import Definitions.hex_fe.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormSiegelBound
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


