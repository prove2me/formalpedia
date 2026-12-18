-- Prove2me | solution 1 for GlobalTheory.Fc.row_aAtG_at_built
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:00:45.365415+00:00
-- url     : https://prove2.me/submissions/e571c34d-0c87-4498-a84a-9123cd77491f

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_52.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BuiltCHasPart
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeliveryAtBundlePointsOfTrueColumnsStatement
import Definitions.hex_f9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowFormsMatchPeriodMapOfFurtherPropertiesStatement
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowAAtGAtBuilt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_0b.Thm_GlobalTheory_Fc_largeBaseProperty_true
import Theorems.hex_7d.hex_7b.Thm_GlobalTheory_Mem_Top_Bl_positionOf_mono
import Theorems.hex_dd.hex_d5.Thm_GlobalTheory_Svd_builtC_hasPart
import Theorems.hex_96.hex_c7.Thm_GlobalTheory_T_holds_at_bundlePoints_of_trueColumns
import Theorems.hex_c7.hex_8d.Thm_GlobalTheory_T_rowFormsMatchPeriodMap_of_furtherProperties
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Fc
namespace GlobalTheory.Fc
theorem _root_.solution (𝒮 : Slots) (hR : 𝒮.Rx = RX) (Lk : LkT Bundle) :
    Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => AllBundlePointProperties.ArithmeticConditionAtBundlePoints S Lk := by
  refine ⟨fun _ _ _ _ _ => True, largeBaseProperty_true, ?_⟩
  refine GlobalTheory.T.holds_at_bundlePoints_of_trueColumns _ Lk fun K X f T c h => ?_
  refine positionOf_mono (P := GoodE 𝒮) ?_ K X f T c h.1
  rintro K B f T w Z c ⟨⟨b, -⟩, -⟩
  refine ⟨(GlobalTheory.Svd.builtC_hasPart 𝒮).1 K B f T w Z c ⟨b⟩, fun a => ?_⟩
  have hx : RX K B f T w Z c.Wt c.O.p0 b.what₂ := hR ▸ b.rx
  exact GlobalTheory.T.rowFormsMatchPeriodMap_of_furtherProperties K B f T w Z c.Wt c.O.p0 b.what₂ hx a
end GlobalTheory.Fc
