-- Prove2me | Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
-- name    : Development_WeilBound_SupplementaryPages_FaceFrameMatrix
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:49:52.652078+00:00
-- url     : https://prove2.me/theorems/f72d2a43-f184-5dd9-bd19-9b6ac29cc706
-- title:
--   Face Frame Matrix
-- statement:
--   Definitions and structural lemmas for Face Frame Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/SupplementaryPages/FaceFrameMatrix.lean

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_1c.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LatticeFramesAtBaseLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def faceLiftPage (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat)
    (hd : NeZero D.host.d) : SlopeBoundParameters :=
  slopeParametersAtScale (xAt3 F R) I J hd
def faceLiftFactor (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat) (hd : NeZero D.host.d)
    (i : Fin D.R.m) : SlopeBoundLiftData D.what₂.LL (faceLiftPage R F I J hd) :=
  liftSlopeDataAtScale R.toRealDat (xAt3 F R) I J hd i
def faceFrameMatrix (R : RealDat3 D A3 Ks) (F : Face3 D A3) (J : SlopeArithmeticParameters R.toRealDat) (i : Fin D.R.m) :
    InfinitePlace D.what₂.LL → Matrix (Fin ((Sb3 R F).dW i)) (Fin ((Sb3 R F).dW i)) ℂ :=
  volumeScaledLatticeFrames (Sb3 R F) (Equiv.refl _) J i
end Formalism.IndefR.Obj


