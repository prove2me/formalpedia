-- Prove2me | Definitions.hex_86.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestrictedWeightFirstTwoEq
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestrictedWeightFirstTwoEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:49:45.29887+00:00
-- url     : https://prove2.me/theorems/8687c3c7-b8db-5cce-b650-859ea8f965c4
-- title:
--   Restricted Weight First Two Eq
-- statement:
--   Definitions and structural lemmas for Restricted Weight First Two Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestrictedWeightFirstTwoEq.lean

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)
end Formalism.MainNotions.TestSideCounting


