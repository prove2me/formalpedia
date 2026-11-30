-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_A_ZSer_iSerSpec__ff57dfa23ee4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T00:51:26.11283+00:00
-- url     : https://prove2.me/submissions/178e36cd-b2bf-4336-abc2-9f4be1c88bff

import Definitions.hex_31.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementG
import Definitions.hex_08.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CompInv
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
import Definitions.hex_ec.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_EqWSerSubst
import Definitions.hex_6c.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_LogExp
import Definitions.hex_f4.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupEqWSeries
import Definitions.hex_35.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_SubstPairSubst
import Theorems.hex_06.hex_f5.Thm_Formalism_L2_Th1_A_chartFlowNegation
import Theorems.hex_c6.hex_b0.Thm_Formalism_L2_Th1_A_iSerSpec_of
import Theorems.hex_60.hex_3b.Thm_Formalism_L2_Th1_A_invariant_differential_units
import Theorems.hex_9c.hex_7a.Thm_Formalism_L2_Th1_A_unit_flow
import Theorems.hex_65.hex_e8.Thm_Formalism_L2_Th1_A_w_series_factorization
import Theorems.hex_8f.hex_49.Thm_Formalism_L2_Th1_A_w_series_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.ZSer
local notation "FF[" W "](" a ", " b ")" =>
  MvPowerSeries.subst (![a, b] : Fin 2 → PowerSeries _) (fgl W)
variable {K : Type u} [Field K] [CharZero K] (W : WeierstrassCurve K)
namespace Formalism.L2.Th1.A.ZSer
theorem _root_.solution : ISerSpec.{u} :=
  iSerSpec_of w_series_spec w_series_factorization invariant_differential_units unit_flow chartFlowNegation
end Formalism.L2.Th1.A.ZSer
