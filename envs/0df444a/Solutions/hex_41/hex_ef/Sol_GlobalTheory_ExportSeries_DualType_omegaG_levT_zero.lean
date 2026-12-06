-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DualType.omegaG_levT_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:44:54.160233+00:00
-- url     : https://prove2.me/submissions/c1a995fe-8d18-49ec-a6d0-a75c16265603

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductions
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGoodStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_45.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTupleStatement
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrameStatement
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_AdjDatumMove_restrictedBlock_self_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepLaw (ResAt UnrOff)
variable {D : D7} {S T : HSp D}
variable {n r : ℕ}
open Classical
namespace GlobalTheory.ExportSeries.DualType
theorem _root_.solution (G : TypeDat D r) {y : ∀ PP : Pl D.host.E, Matrix (Fin n) (Fin r) (kP PP)}
    (h : ¬ ((∀ PP ∈ G.Pg, LowZero r (y PP)) ∧ ∃ g : G0 G.Pg r, (∀ PP : ↥G.Pg, (g PP).val = topL r (y PP.1)) ∧ g ∈ G.P.H)) :
    omegaG G.levT G.muC y = 0 := by
  unfold omegaG
  refine dif_neg fun h' => h ⟨h'.1, ?_⟩
  obtain ⟨g, h1, -, h3⟩ := h'.2
  refine ⟨g, h1, ?_⟩
  rwa [show (fun PP => upperLeftBlock G.levT.hr (g PP)) = g from funext fun PP => GlobalTheory.AdjDatumMove.restrictedBlock_self_apply _] at h3
end GlobalTheory.ExportSeries.DualType
