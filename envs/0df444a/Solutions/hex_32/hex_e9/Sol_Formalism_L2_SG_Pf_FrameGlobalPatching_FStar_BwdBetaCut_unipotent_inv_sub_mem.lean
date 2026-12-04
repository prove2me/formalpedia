-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaCut.unipotent_inv_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:08:16.032903+00:00
-- url     : https://prove2.me/submissions/56d177e0-913e-4699-b825-d69dd39a5dfc

import Mathlib
import Definitions.hex_f6.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBeta
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_8b.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaT
import Theorems.hex_44.hex_fa.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_unipotent_preserves_orth
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open BwdCut BwdBetaCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
variable {u u' F0 what₂}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaCut
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaCut
theorem _root_.solution {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ unipotentFrameFixers F0) {v : (VS D).V}
    (hv : v ∈ orth (VS D) (Xsp (lf D F0))) : v - n.symm v ∈ Xsp (lf D F0) := by
  have h1 : n.symm v ∈ orth (VS D) (Xsp (lf D F0)) := by
    rw [← unipotent_preserves_orth hn] at hv
    rw [Submodule.mem_map_equiv] at hv
    exact hv
  have h2 := hn.2.2.1 _ h1
  rwa [LinearEquiv.apply_symm_apply] at h2
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaCut
