-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameOperators.conjL_hsEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:01.25142+00:00
-- url     : https://prove2.me/submissions/c5ba2f01-8ec4-42f3-acfb-2c1743fe9887

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_d4.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrame
import Theorems.hex_d9.hex_99.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOperators_opOf_hsEmb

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOperators
open Formalism.L2.SG.PackageTie
variable {Wq Wp : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameOperators
theorem _root_.solution (U : Wp ≃ₗᵢ[ℂ] Wp) (U' : Wq ≃ₗᵢ[ℂ] Wq) (A : Wq →L[ℂ] Wp) :
    conjL U U' (hsEmb A) = hsEmb ((U : Wp →L[ℂ] Wp).comp (A.comp (U'.symm : Wq →L[ℂ] Wq))) := by
  show hsEmb (conjOp U U' (opOf (hsEmb A))) = _
  rw [opOf_hsEmb]
  rfl
end Formalism.L2.SG.Pf.RowForm.ClassFrameOperators
