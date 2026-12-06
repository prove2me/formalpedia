-- Prove2me | solution 2 for GlobalTheory.TypeAsm.CovTrans.back_trI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:54.361378+00:00
-- url     : https://prove2.me/submissions/8e87c5ec-5a44-4347-934d-dfd2887acd2c

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
import Theorems.hex_f4.hex_a3.Thm_GlobalTheory_TypeAsm_CovTrans_conj_cancel
import Theorems.hex_6a.hex_1a.Thm_P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__coe_6160dfd058a4
import Theorems.hex_71.hex_2e.Thm_GlobalTheory_TypeAsm_CovTrans_trI_of
import Theorems.hex_ce.hex_0b.Thm_GlobalTheory_TypeAsm_CovTrans_vOf_pl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
namespace GlobalTheory.TypeAsm.CovTrans
theorem _root_.solution (a : X.B.I.Ginf) : back C (trI C a) = a := by
  funext v
  unfold back
  rw [trI_of, conj_cancel _ _ (C.isT _).2.1, vOf_pl]
  exact mkUJ'_coe _
end GlobalTheory.TypeAsm.CovTrans
