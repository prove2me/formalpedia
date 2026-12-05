-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.om_orthX
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:22:04.648602+00:00
-- url     : https://prove2.me/submissions/c4be4082-d169-4fb5-8b60-e12e961fccc1

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_04.hex_c6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_cs
import Theorems.hex_ae.hex_e0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_orthX_of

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem solution {T T' : E} {F : FlagG S r T} {F' : FlagG S r T'} {v : S.V} (h : OmV F F' v) :
    v ∈ orth S F.X := by
  exact orthX_of F fun i => by rw [← fvec_cs, h.2]; simp [Fin.castSucc_ne_last]
