-- Prove2me | Definitions.hex_72.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecayStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecayStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:55:58.770163+00:00
-- url     : https://prove2.me/theorems/72cc5475-6aba-5853-bb93-f82ef69ed358
-- title:
--   Cusp Form Rapid Decay Statement
-- statement:
--   Definitions and structural lemmas for Cusp Form Rapid Decay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormRapidDecayStatement.lean

import Mathlib
import Definitions.hex_bc.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecay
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


