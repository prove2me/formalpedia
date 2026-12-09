-- Prove2me | solution 1 for Formalism.L2.Col.recGLev_fr_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:02:43.196966+00:00
-- url     : https://prove2.me/submissions/32cf2c76-25f4-40fa-8e52-6b5cc6bfc688

import Definitions.hex_c4.hex_c5.Def_Formalism_LocalToGlobal_Columns_TiedCls
import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_49.hex_67.Def_Formalism_LocalToGlobal_Columns_TiedGlev
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Theorems.hex_17.hex_b6.Thm_Formalism_L2_Col_recGLev_fr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (aOf skipOf fcOf InJ)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (S : GSplit (Pr := d.Pr) d.sp.cm) (hCh : d.Ch.Ok)
  (hl : d.lev = colLevS d.Ch) (hlP : d.levP = (rowTyG d.Ch (rPsharp d.Ch)).inv)
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u u' : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m)
    (him : i < d.R.m) : (recGLev a S hCh hl hS hH hP u i hi).fr = (recGLev a S hCh hl hS hH hP u' i hi).fr := by
  rw [recGLev_fr, recGLev_fr]
  funext j v h
  unfold recUnit
  rw [if_neg him.ne, if_neg him.ne]
end Formalism.L2.Col
