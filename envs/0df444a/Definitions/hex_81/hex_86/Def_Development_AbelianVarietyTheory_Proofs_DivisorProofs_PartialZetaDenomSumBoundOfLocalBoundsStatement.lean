-- Prove2me | Definitions.hex_81.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBoundsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:52:01.524048+00:00
-- url     : https://prove2.me/theorems/8186a6c6-4ae9-5370-8ea6-fce51f260311
-- title:
--   Partial Zeta Denom Sum Bound Of Local Bounds Statement
-- statement:
--   Definitions and structural lemmas for Partial Zeta Denom Sum Bound Of Local Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaDenomSumBoundOfLocalBoundsStatement.lean

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBounds
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors


