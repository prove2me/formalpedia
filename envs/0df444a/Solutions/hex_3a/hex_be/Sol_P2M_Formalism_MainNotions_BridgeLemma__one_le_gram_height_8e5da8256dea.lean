-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_height_8e5da8256dea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:06.28831+00:00
-- url     : https://prove2.me/submissions/80b347a7-264d-482d-834f-3c2e69e92748

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Theorems.hex_a1.hex_75.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546
import Theorems.hex_64.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__pow_le_gram_height_4de332da9f40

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (C : ℝ) (Z : GramM D) : 1 ≤ HHZ D large₂.sc.b C Z := by
  refine le_trans ?_ (pow_le_gram_height D large₂ C Z)
  exact Real.one_le_rpow (one_le_scale D large₂) (by positivity)
end Formalism.MainNotions.BridgeLemma₂
