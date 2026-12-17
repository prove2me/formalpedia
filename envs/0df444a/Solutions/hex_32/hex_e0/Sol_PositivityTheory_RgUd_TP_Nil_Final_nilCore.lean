-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Final.nilCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:32:45.107973+00:00
-- url     : https://prove2.me/submissions/6a861ac9-179c-4c44-82d1-1e7e01228738

import Definitions.hex_60.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_SuppCongr
import Definitions.hex_ca.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_OrbQ
import Definitions.hex_f0.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_FibreQuotientHolds
import Definitions.hex_e3.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BaseVanishing_VanOf
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_ContinuousHom
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_NilCore
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_db.hex_b1.Thm_PositivityTheory_RgUd_TP_Nil_Asm_nilCore_of
import Theorems.hex_79.hex_aa.Thm_PositivityTheory_RgUd_TP_Nil_Base_baseQ
import Theorems.hex_b6.hex_a0.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_fibQ
import Theorems.hex_bd.hex_e2.Thm_PositivityTheory_RgUd_TP_Nil_Four_fourQ
import Theorems.hex_4d.hex_bf.Thm_PositivityTheory_RgUd_TP_Nil_Orb_orbQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Final
open PositivityTheory.RgUd.TP
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Nil.Final
theorem _root_.solution (hT : TraceForm k) (hU : PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k)) : NilCore k :=
  PositivityTheory.RgUd.TP.Nil.Asm.nilCore_of k (PositivityTheory.RgUd.TP.Nil.Four.fourQ k) (PositivityTheory.RgUd.TP.Nil.Orb.orbQ k)
    (PositivityTheory.RgUd.TP.Nil.Fib2.fibQ k) (PositivityTheory.RgUd.TP.Nil.Base.baseQ k) hT hU
end PositivityTheory.RgUd.TP.Nil.Final
