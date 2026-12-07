-- Prove2me | Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:58:54.112478+00:00
-- url     : https://prove2.me/theorems/c87238e5-9b97-5205-9818-5fae3a05199a
-- title:
--   Whittaker Rank Extension Bound Statement
-- statement:
--   Definitions and structural lemmas for Whittaker Rank Extension Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRankExtensionBoundStatement.lean

import Mathlib
import Definitions.hex_6b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBound
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_89.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientRealisedBySubrepsStatement
import Definitions.hex_df.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSubquotientIffWhittakerQuotientStatement
import Definitions.hex_4d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelSupDistributesSubrepsStatement
import Definitions.hex_8a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoGenericSubquotientsImpossibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct


