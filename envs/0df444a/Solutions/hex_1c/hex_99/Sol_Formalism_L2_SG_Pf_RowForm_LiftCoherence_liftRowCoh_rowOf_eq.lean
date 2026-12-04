-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.LiftCoherence.liftRowCoh_rowOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:47:57.705013+00:00
-- url     : https://prove2.me/submissions/5788122a-049e-44ad-852c-f1ddd0b71c5d

import Mathlib
import Definitions.hex_e7.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Torsor
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_33.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCoh
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
open Formalism.L2.SG.Pf.RowForm.LiftCoherence
variable {X Y u u'}
namespace Formalism.L2.SG.Pf.RowForm.LiftCoherence
theorem _root_.solution {s s' : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')}
    (hl : s'.lam = s.lam) (hl' : s'.lam' = s.lam')
    (hi : iotaOf Y.TR (Y.cs u) (Y.cs u') s' = iotaOf Y.TR (Y.cs u) (Y.cs u') s) :
    (Y.tO u u').rowOf s' = (Y.tO u u').rowOf s := by
  show rowOf Y.TR (Y.cs u) (Y.cs u') s' = rowOf Y.TR (Y.cs u) (Y.cs u') s
  unfold rowOf
  rw [hi]
  congr 1
  · exact Subtype.ext hl
  · congr 1
    exact Subtype.ext hl'
end Formalism.L2.SG.Pf.RowForm.LiftCoherence
