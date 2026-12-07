-- Prove2me | solution 2 for GlobalTheory.VacBridge.evI_infAd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:34:16.417871+00:00
-- url     : https://prove2.me/submissions/9ed4a0a9-f284-4bca-b036-484bf1b5d9ea

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_68.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinat
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_FockVacuum_evI_infAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacBridge
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem _root_.solution (x : mixedEmbedding.mixedSpace F) : evI F (infAd x) = x := by
  first
  | exact (GlobalTheory.FockVacuum.evI_infAd x)
  | (intros; exact (GlobalTheory.FockVacuum.evI_infAd x))
  | (apply GlobalTheory.FockVacuum.evI_infAd <;> first | assumption | infer_instance)
