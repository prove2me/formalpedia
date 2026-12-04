-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.sTw_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:32:05.713492+00:00
-- url     : https://prove2.me/submissions/bf75b570-d478-4640-8103-574ab7b770df

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
import Theorems.hex_04.hex_c0.Thm_Formalism_MainNotions_G_CmpJ_StepIn_kTw_ne
import Theorems.hex_64.hex_ff.Thm_Formalism_MainNotions_G_CmpJ_atInf_det_unit
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
open Formalism.MainNotions.G.CmpJ.StepIn
variable {S}
namespace Formalism.MainNotions.G.CmpJ.StepIn
theorem _root_.solution (β : S.Ch) (cl : {c // S.chOf c = β}) (B' : GL (Fin (D.R.N i)) D.host.E) : S.sTw β cl B' ≠ 0 :=
  mul_ne_zero (mul_ne_zero (S.kTw_ne β) (Units.ne_zero _))
    (Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (atInf_det_unit (embT D) B'⁻¹ τ).ne_zero)
end Formalism.MainNotions.G.CmpJ.StepIn
