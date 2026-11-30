-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ninlam_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:58:32.885028+00:00
-- url     : https://prove2.me/submissions/bb6ef0d7-1211-4196-aa4f-79a795d10f69

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Theorems.hex_91.hex_0a.Thm_Formalism_MainNotions_N_Ln34_ninLamPf_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : NinLamStep := by
  intro D HW F Cm CA CB CK hA l _ hl K LL hG π' E hp9 T h' hcrys hjumps
  have hT1 := hA.1 l K 1 LL hG
  have hP5 := hT1.2.2.2.2.1
  obtain ⟨w, hw⟩ := hp9.2.2.2.2.1
  have hJ : Formalism.MainNotions.DeltaInvariantLattices.JumpsLet ((HW l).W K 1 LL hG) T (fun _ => h') (fun _ => h') := by
    intro τ i _
    exact hjumps τ
  have h5 := (hP5 T (fun _ => h') (fun _ => h') hcrys hJ).2.1
  exact ninLamPf_local _ T _ h' w ((HW l).W_s K 1 LL hG) hw h5
end Formalism.MainNotions.N.Ln34
