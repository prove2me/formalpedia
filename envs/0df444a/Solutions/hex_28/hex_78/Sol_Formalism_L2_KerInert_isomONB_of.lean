-- Prove2me | solution 1 for Formalism.L2.KerInert.isomONB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:38:05.231612+00:00
-- url     : https://prove2.me/submissions/6368b1cc-44f2-429c-be6b-a9f49026ed67

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Definitions.hex_bd.hex_0f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMIsom
import Theorems.hex_1c.hex_f6.Thm_Formalism_L2_KerInert_MMIsom_isomStd_frames
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_b3.hex_c0.Thm_Formalism_L2_Th1_Top_frobExistsH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.L2.Ker
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat pow4 imgLat relIdx StdData Th alphaQ kernel4 tens4 blk4 IsIsom)
namespace Formalism.L2.KerInert
theorem _root_.solution (hC : ConjExt) (hF : FrameONB) : IsomONB := by
  intro D cc δ B hcc hδ p _ h5 hj lam ι hι
  obtain ⟨g₁, e, hI, hfr⟩ := MMIsom.isomStd_frames D cc δ B hcc hδ p h5 hj ι
  obtain ⟨σ, hσ⟩ := Formalism.L2.Th1.Top.frobExistsH p h5
  obtain ⟨γ, B', hF'⟩ := hfr σ hσ
  obtain ⟨σp, hσp⟩ := hC D p h5 hj lam
  exact ⟨g₁, e, σ, γ, B', σp, hI, hσ, hF', hσp,
    hF D cc δ B hcc hδ p h5 hj lam ι hι g₁ hI.1 hI.2.1 hI.2.2.1 σ hσ γ B' hF' σp hσp⟩
end Formalism.L2.KerInert
