-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__sqrt_le_add_one_9aff21714d55
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:04:36.122622+00:00
-- url     : https://prove2.me/submissions/345b55c1-1d51-4cc9-90a9-a21d97cbb3c0

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (r : ℝ) (hr : 0 ≤ r) : Real.sqrt r ≤ r + 1 := by
  nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg r, sq_nonneg (Real.sqrt r - 1)]
end Formalism.MainNotions.BridgeLemma₂
