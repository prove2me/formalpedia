-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.lattice_flag_relation_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:36:28.132482+00:00
-- url     : https://prove2.me/submissions/3a9713b4-1e08-4e74-8cd7-88539f838292

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
import Theorems.hex_2a.hex_68.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_unipotent_fixer_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.AtPt Matrix Polynomial
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
theorem _root_.solution {T' : D.host.E} {Λ : Submodule (𝓞 D.host.E) (VS D).V} {A B : LFlag (VS D) D.R.rS T'}
    (h : NilradicalFlagMoved F0 Λ A B) : NilradicalFlagMoved F0 Λ B A := by
  obtain ⟨k, hk, he, hz⟩ := h
  exact ⟨k.symm, unipotent_fixer_symm hk, fun a => (LinearEquiv.symm_apply_eq _).2 (he a).symm,
    (LinearEquiv.symm_apply_eq _).2 hz.symm⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
