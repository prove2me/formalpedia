-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.gHat_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:53:20.37086+00:00
-- url     : https://prove2.me/submissions/71656305-c268-41e3-9801-1b6aac991aba

import Definitions.hex_29.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_StepLiftG
import Definitions.hex_0d.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
import Theorems.hex_67.hex_b4.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_det_ph
import Theorems.hex_11.hex_96.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gramUnit_split_holds
import Theorems.hex_8e.hex_7e.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_isUnit_iff_ph
import Theorems.hex_58.hex_92.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_map_gramG
import Theorems.hex_09.hex_56.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_q_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hs : M.split = some g) {T T' : F} {TT : M.R} {Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    {Z Zσ : M.Mat (r + 1)} (h : GHyp M g T T' TT Zh Z Zσ) : IsUnit (gHat g Zh T T').det := by
  have hq := q_ne g
  have hU := gramUnit_split_holds F E M g r T T' TT Zh Z Zσ h
  obtain ⟨h1, -⟩ := (isUnit_iff_ph (g := g) _).1 hU
  rw [det_ph, map_gramG, Matrix.det_mul, Matrix.det_mul] at h1
  exact isUnit_iff_ne_zero.2 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h1).1).2
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
