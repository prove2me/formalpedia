-- Prove2me | solution 1 for GlobalTheory.Svd.StdTie.intro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T20:57:29.909012+00:00
-- url     : https://prove2.me/submissions/593ca20e-15b3-41dc-82f2-04680d2f3d40

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Svd
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
namespace GlobalTheory.Svd
namespace StdTie
theorem _root_.solution {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {l0 : I.Law0 l} {Z : TC.Later B (I.cols l)}
    {O : Obj (I.rec7 l Z)} {t : KerEntTied O.ex} (h : StdAt I l l0 Z O t) : StdTie (I.rec7 l Z) O t :=
  ⟨B, X, I, l, l0, Z, O, t, h, rfl⟩
end StdTie
end GlobalTheory.Svd
