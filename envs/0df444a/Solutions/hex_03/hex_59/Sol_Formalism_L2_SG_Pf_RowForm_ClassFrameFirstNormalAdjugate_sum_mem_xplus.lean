-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate.sum_mem_xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:43:31.414351+00:00
-- url     : https://prove2.me/submissions/bd47a1c3-58ee-495c-a4ce-aba8bb4ebb22

import Mathlib
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Theorems.hex_f6.hex_9e.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_fvec_mem_xplus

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
theorem _root_.solution (F : FlagG S r T) (c : Fin (r + 1) → E) : ∑ a, c a • F.fvec a ∈ F.Xplus :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (fvec_mem_xplus F a)
end Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
