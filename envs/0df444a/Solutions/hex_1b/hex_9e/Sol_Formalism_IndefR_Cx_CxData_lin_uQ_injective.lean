-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.lin_uQ_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:46:36.315877+00:00
-- url     : https://prove2.me/submissions/52a2f270-9fb7-4f21-8a1a-bf2548d730d7

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Theorems.hex_3f.hex_b1.Thm_Formalism_IndefR_Cx_CxData_gram_uQ
import Theorems.hex_74.hex_0b.Thm_Formalism_L2_DIV_BlockDat_XQ_quot
import Theorems.hex_7f.hex_bf.Thm_Formalism_L2_DIV_metOfSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (hW : (lv (fc X.zs) b).WF) (hn : 0 < X.nP b) (hIso : X.IsoR cr b) (t : Bs.Tup) :
    Function.Injective (lin (X.uQ cr b t)) := by
  refine lin_injective (Matrix.linearIndependent_of_posDef_gram ?_)
  rw [X.gram_uQ cr b hIso t]
  exact (metOfSpec _ _ (hW.XQ_quot t Bs.v0).1).1.smul (Complex.zero_lt_real.mpr hn)
end Formalism.IndefR.Cx.CxData
