-- Prove2me | solution 1 for Formalism.L2.Col.conjO_gz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:07:38.469837+00:00
-- url     : https://prove2.me/submissions/3b6ea576-476f-47db-a9bc-fc410d413234

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_16.hex_c3.Thm_Formalism_L2_Col_conjO_iO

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
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (a b : ℤ) : (gaussFields ι LL hE).conjO (gz ι LL hE a b) = gz ι LL hE a (-b) := by
  unfold gz
  rw [map_add, map_mul, map_intCast, map_intCast, conjO_iO]
  push_cast
  ring
end Formalism.L2.Col
