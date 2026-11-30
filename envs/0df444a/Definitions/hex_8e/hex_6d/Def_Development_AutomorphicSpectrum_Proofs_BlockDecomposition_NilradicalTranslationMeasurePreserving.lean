-- Prove2me | Definitions.hex_8e.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreserving
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreserving
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T17:40:24.621941+00:00
-- url     : https://prove2.me/theorems/8e6d9d0d-6fcd-43da-9986-b9b1f336389b
-- title:
--   Nilradical Translation Measure Preserving
-- statement:
--   Definitions and structural lemmas for Nilradical Translation Measure Preserving, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalTranslationMeasurePreserving.lean

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.LocVan
end GlobalTheory.CompanionTheory.LocVan


