-- Prove2me | Definitions.hex_fc.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslationLieConjugateStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslationLieConjugateStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:16:41.167334+00:00
-- url     : https://prove2.me/theorems/fcd5b7c8-f415-53da-ac3d-62f03e7130f2
-- title:
--   Right Translation Lie Conjugate Statement
-- statement:
--   Definitions and structural lemmas for Right Translation Lie Conjugate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightTranslationLieConjugateStatement.lean

import Mathlib
import Definitions.hex_b3.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslationLieConjugate
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff


