-- Prove2me | solution 1 for P2M_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_card_stabilizer_dvd__d51db86537c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:49:48.681871+00:00
-- url     : https://prove2.me/submissions/a6e48031-fe3f-44cb-8800-1e6f4ea0af99

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_92.hex_96.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPerTw
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPerTw
variable {D : D7}
namespace Formalism.MainNotions.DIV.HookProducts.AdmPerTw
theorem _root_.solution (hD : DGamDef D) (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (c : (T.fm u μ).clsP) :
    Nat.card ((T.fm u μ).stabilizer₂ c) ∣ (D.mem u).C.DGam := by
  rw [← DGamDef.one hD u u μ]
  refine dvd_trans ?_ ((D.chTw u μ).dvd_DGam D.R.m le_rfl ((T.fm u μ).til c))
  rw [Nat.card_congr (MonoidHom.ofInjective ((T.fm u μ).stabMap_inj c)).toEquiv]
  exact Subgroup.card_subgroup_dvd_card _
end Formalism.MainNotions.DIV.HookProducts.AdmPerTw
