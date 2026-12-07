-- Prove2me | Definitions.hex_8c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:50:13.042545+00:00
-- url     : https://prove2.me/theorems/8ce49e52-3d45-5683-a5dc-dc49600f7b82
-- title:
--   Unitary Adelic Iwasawa Statement
-- statement:
--   Definitions and structural lemmas for Unitary Adelic Iwasawa Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryAdelicIwasawaStatement.lean

import Mathlib
import Definitions.hex_04.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawa
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


