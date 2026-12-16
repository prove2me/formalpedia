-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCmpLift.phiC_mem_ValC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:37:55.756483+00:00
-- url     : https://prove2.me/submissions/7fafe2ae-223a-4bdf-b31c-3a3347184132

import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLift
import Theorems.hex_1d.hex_e7.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foValC_tr
import Theorems.hex_87.hex_df.Thm_Formalism_MainNotions_G_CmpJ_mem_ValC_shW
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLift
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PCmpLift
theorem _root_.solution (S : StepIn M i hi G) (β : S.Ch) (hV : EvValLe S β) (γ0 : GL (Fin (D.R.N i)) D.host.E)
    {Q : XR (Hc S β).P ℂ} (hQ : Q ∈ VtupR (Hc S β).P ℂ) :
    phiC S β γ0 Q ∈ Formalism.L2.Forms.ValC (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) (lamTG M i) := by
  have h1 := foValC_tr (M.lam i) (Formalism.L2.Forms.atInf (embT D) γ0.1) (foInf_unit (embT D) γ0) (hV Q hQ)
  have h2 := (mem_ValC_shW (D.R.N_pos i) (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) (M.lam i) (cTw D i) 1 one_ne_zero
    (phiC S β γ0 Q)).2
  refine h2 ?_
  convert h1 using 1
  funext z
  change 1 * detF (cTw D i) z * ((detF (cTw D i) z)⁻¹ * _) = _
  rw [one_mul, ← mul_assoc, mul_inv_cancel₀ (detF_ne _ _), one_mul]
  rfl
end Formalism.MainNotions.G.CmpJ.PCmpLift
