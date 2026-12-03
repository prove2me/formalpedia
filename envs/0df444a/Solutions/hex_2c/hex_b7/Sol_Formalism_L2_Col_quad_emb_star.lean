-- Prove2me | solution 1 for Formalism.L2.Col.quad_emb_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:51:05.913799+00:00
-- url     : https://prove2.me/submissions/1ee2cf22-0d18-4016-86dd-268e8f177541

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_7c.hex_00.Thm_Formalism_L2_Col_quadInc_val
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_83.hex_e0.Thm_Formalism_L2_DIV_CoF_val_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (d : ℕ) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ d ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (x : KQ d) :
    quadInc d ι LL hE (cLL ι (KQ d) x) = (star (quadInc d ι LL hE x) : CoF ι LL) := by
  apply CoF.val_injective ι LL
  calc CoF.val ι LL (quadInc d ι LL hE (cLL ι (KQ d) x)) = ((cLL ι (KQ d) x : KQ d) : Qb) := quadInc_val d ι LL hE _
    _ = conjQb ι x := cLL_coe ι (KQ d) x
    _ = conjQb ι (CoF.val ι LL (quadInc d ι LL hE x)) := congrArg _ (quadInc_val d ι LL hE x).symm
    _ = CoF.val ι LL (star (quadInc d ι LL hE x)) := (CoF.val_star ι LL _).symm
end Formalism.L2.Col
