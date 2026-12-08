-- Prove2me | solution 3 for GlobalTheory.LocOver.Check.moveT_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:47:05.456974+00:00
-- url     : https://prove2.me/submissions/62b1ba37-de30-4d18-9702-182e6a6f0561

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OverOfIsTermOver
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs
variable {D : D7}
variable {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem solution {p : PlF D} {Mp : Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p)
    (t : Loc.Term (Vp D p) Mp D.R.rS) : moveT g t = move g t := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold moveT; try unfold move; first | rfl | ring | abel | norm_num | simp_all | grind)
