-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Fin.idem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:46.63827+00:00
-- url     : https://prove2.me/submissions/9e0f16dd-4e37-49f2-bab1-b802159a2b1c

import Definitions.hex_5c.hex_9e.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_CoefficientSpans
import Definitions.hex_43.hex_25.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FinStmt
import Definitions.hex_b5.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealStmt
import Definitions.hex_a9.hex_da.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ActsEx
import Definitions.hex_1e.hex_05.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_KAtCompact
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_b1.hex_5e.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_evFin_idem
import Theorems.hex_77.hex_11.Thm_PositivityTheory_ThK_Vac_liftV_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
  {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
namespace PositivityTheory.ThKG.Loc.Cone.Fin
theorem _root_.solution (v : Pl F) : idem F v * idem F v = idem F v := by
  have := PositivityTheory.ThK.Vac.liftV_mul v 1 (idem F v)
  rwa [evFin_idem, mul_one] at this
end PositivityTheory.ThKG.Loc.Cone.Fin
