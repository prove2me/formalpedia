-- Prove2me | Definitions.hex_9f.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStepAlt
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStepAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:10:53.924967+00:00
-- url     : https://prove2.me/theorems/9fa3eff6-f68f-50b7-b55d-55c645fb5759
-- title:
--   Size Step Alt
-- statement:
--   Definitions and structural lemmas for Size Step Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SizeStepAlt.lean

import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
end Formalism.MainNotions.Proposition5Numerics


