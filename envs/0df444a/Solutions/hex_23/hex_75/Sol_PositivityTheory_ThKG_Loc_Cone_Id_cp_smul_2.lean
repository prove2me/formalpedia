-- Prove2me | solution 2 for PositivityTheory.ThKG.Loc.Cone.Id.cp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:37.378311+00:00
-- url     : https://prove2.me/submissions/2b8f2bba-feb6-4739-9979-077b21772a70

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_d6.hex_c2.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_tmul
import Theorems.hex_44.hex_6d.Thm_PositivityTheory_ThKG_Loc_Cone_Id_smul_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKG.Loc.Cone.Id
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (a : AF F) (x : AE F E) :
    cp F w (a • x) = complMap rfl (evFin F (w.under (𝓞 F)) a) * cp F w x := by
  rw [smul_eq, map_mul, cp_tmul, map_one, mul_one]
end PositivityTheory.ThKG.Loc.Cone.Id
