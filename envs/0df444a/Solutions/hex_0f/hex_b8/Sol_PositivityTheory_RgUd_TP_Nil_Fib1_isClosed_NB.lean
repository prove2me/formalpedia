-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib1.isClosed_NB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:51:08.915071+00:00
-- url     : https://prove2.me/submissions/2f1bccff-5e07-41e7-9037-338c4340d563

import Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Definitions.hex_33.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ZpartUnique
import Theorems.hex_bb.hex_88.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_isClosed_Bz
import Theorems.hex_b7.hex_fe.Thm_PositivityTheory_RgUd_T_Desc_Asm_isClosed_Bz
import Theorems.hex_0b.hex_04.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_isClosed_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Fib1
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : IsClosed (NB Z) :=
  (isClosed_Bz Z).inter PositivityTheory.RgUd.T.Nil.Orb.Ozn.isClosed_nilpotent
end PositivityTheory.RgUd.TP.Nil.Fib1
