-- Prove2me | solution 1 for GlobalTheory.VacFixKAt.evFin_eAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:15.837395+00:00
-- url     : https://prove2.me/submissions/73ff9c0f-5532-4fab-937e-f8b976364cd7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabiliserFixesVacuumStatement
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_20.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplit
import Theorems.hex_97.hex_f5.Thm_GlobalTheory_InertAvgDual_liftV_one_mul
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_InertLocField_liftV_one_mul
import Theorems.hex_e8.hex_c8.Thm_GlobalTheory_LatVacArith_liftV_one_mul
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_2f.hex_3e.Thm_GlobalTheory_SwapAtPlace_liftV_one_mul
import Theorems.hex_54.hex_59.Thm_GlobalTheory_ThK_LocalOps_liftV_one_mul
import Theorems.hex_47.hex_a1.Thm_GlobalTheory_WeilLocalityW_liftV_one_mul
import Theorems.hex_bb.hex_41.Thm_GlobalTheory_WeilLocality_liftV_one_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.VacFixKAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.VacFixKAt
theorem _root_.solution (v : Pl F) (a : AF F) : evFin F v (eAt v * a) = evFin F v a := by
  rw [GlobalTheory.ThK.LocalOps.liftV_one_mul, GlobalTheory.LatVac.evFin_liftV]
end GlobalTheory.VacFixKAt
