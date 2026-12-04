-- Prove2me | solution 1 for Formalism.L2.DIV.qLocTied_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:51:43.908924+00:00
-- url     : https://prove2.me/submissions/f2086fbf-44ca-4223-a56a-8e8db23f28be

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.DIV
theorem _root_.solution (Tp : TupTied D C nch) (Z : DivX D) (hE : ∀ μ, IsEmpty (Z.QPl μ)) (PQ) : QLocTied Tp Z PQ := by
  constructor <;> intro μ v <;> exact (hE μ).elim v
end Formalism.L2.DIV
