-- Prove2me | solution 2 for GlobalTheory.InertBridgeVac.evFin_half_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:41:49.641483+00:00
-- url     : https://prove2.me/submissions/f3cdb374-e48e-41e6-ab34-9011bd6b998d

import Mathlib
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertLocalUniformizerImports
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_31.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceVacuumIsLocalVacuumChart
import Theorems.hex_bb.hex_1c.Thm_GlobalTheory_DblVacGauss_evFin_invOf_two_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertBridgeVac
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : Pl F) (h : (2 : 𝓞 F) ∉ v.asIdeal) :
    evFin F v (⅟(2 : AF F)) ∈ v.adicCompletionIntegers F := by
  first
  | exact (GlobalTheory.DblVacGauss.evFin_invOf_two_mem v h)
  | (intros; exact (GlobalTheory.DblVacGauss.evFin_invOf_two_mem v h))
  | (apply GlobalTheory.DblVacGauss.evFin_invOf_two_mem <;> first | assumption | infer_instance)
