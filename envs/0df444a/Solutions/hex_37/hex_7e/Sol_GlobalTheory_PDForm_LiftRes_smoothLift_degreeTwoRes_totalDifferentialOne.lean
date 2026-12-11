-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.smoothLift_degreeTwoRes_totalDifferentialOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T20:58:32.34072+00:00
-- url     : https://prove2.me/submissions/3931599d-cb8b-40fa-bbaf-48852d610ceb

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_30.hex_de.Thm_GlobalTheory_PDForm_LiftRes_map0
import Theorems.hex_8e.hex_15.Thm_GlobalTheory_PDForm_LiftRes_map1
import Theorems.hex_56.hex_7d.Thm_GlobalTheory_PDForm_LiftRes_d0e
import Theorems.hex_16.hex_8b.Thm_GlobalTheory_PDForm_LiftRes_d1e
import Theorems.hex_cd.hex_0e.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeOneRes_component_eq
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.LiftRes
theorem _root_.solution {k : (KL Λ).T1} {w : Tot1 (OAff D.s)} (h : Λ.Res1 k w) :
    Λ.Res2 ((KL Λ).D1 k) (dTot1 _ w) := by
  refine ⟨fun U V W a b ↦ ?_, fun U V a ↦ ?_, fun U ↦ ?_⟩
  · change (KL Λ).M0.map b (k.1 U V a) - k.1 U W (a ≫ b) + k.1 V W b =
      Λ.e W (mp (OAff D.s) b (w.1 U V a) - w.1 U W (a ≫ b) + w.1 V W b)
    rw [h.1, h.1, h.1, map0, map_add, map_sub]
  · change k.2 V - (KL Λ).M1.map a (k.2 U) - (KL Λ).d0 V (k.1 U V a) =
      f1 Λ V (w.2 V - p1 (OAff D.s) a (w.2 U) - KaehlerDifferential.D D.R _ (w.1 U V a))
    rw [smoothLift_degreeOneRes_component_eq Λ h, smoothLift_degreeOneRes_component_eq Λ h, h.1, map1, d0e, map_sub, map_sub]
  · change (KL Λ).d1 U (k.2 U) = fm Λ U 2 (dOne _ _ (w.2 U))
    rw [smoothLift_degreeOneRes_component_eq Λ h, d1e]
end GlobalTheory.PDForm.LiftRes
