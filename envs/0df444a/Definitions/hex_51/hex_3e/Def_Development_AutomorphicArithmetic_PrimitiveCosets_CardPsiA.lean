-- Prove2me | Definitions.hex_51.hex_3e.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CardPsiA
-- name    : Development_AutomorphicArithmetic_PrimitiveCosets_CardPsiA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-25T01:53:29.072886+00:00
-- url     : https://prove2.me/theorems/513e6b89-2d8e-5f14-98b8-6b2fddcce7a2
-- title:
--   Card Psi A
-- statement:
--   Definitions and structural lemmas for Card Psi A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/CardPsiA.lean

import Definitions.hex_71.hex_01.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CoreAtH
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Comparison₂ Deduction.CH Formalism Formalism.HC Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr
  Formalism.LFunctionChainParameters.LChain Formalism.LFunctionChainParameters.LHost


