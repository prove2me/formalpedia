-- Prove2me | solution 2 for GlobalTheory.TypeAsm.CovTrans.trI_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:20.360119+00:00
-- url     : https://prove2.me/submissions/1e0d6ded-98d2-45c8-bc6e-b56b6cc243be

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
import Theorems.hex_f4.hex_a3.Thm_GlobalTheory_TypeAsm_CovTrans_conj_cancel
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
theorem _root_.solution : Function.Injective (trI C) := by
  intro a b h
  funext v
  have e := congrArg Matrix.of (congrFun h (X.pl v))
  rw [trI_of, trI_of] at e
  have e2 : C.Q (X.pl v) * (C.Qi (X.pl v) * Formalism.MainNotions.S.uMat (a (vOf X (X.pl v))) * C.Q (X.pl v)) * C.Qi (X.pl v) =
      C.Q (X.pl v) * (C.Qi (X.pl v) * Formalism.MainNotions.S.uMat (b (vOf X (X.pl v))) * C.Q (X.pl v)) * C.Qi (X.pl v) := by rw [e]
  rw [conj_cancel _ _ (C.isT _).2.1, conj_cancel _ _ (C.isT _).2.1, vOf_pl] at e2
  exact Subtype.ext (Units.ext e2)
end GlobalTheory.TypeAsm.CovTrans
