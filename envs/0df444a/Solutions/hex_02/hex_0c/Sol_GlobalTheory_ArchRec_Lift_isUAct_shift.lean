-- Prove2me | solution 1 for GlobalTheory.ArchRec.Lift.isUAct_shift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:17:21.398208+00:00
-- url     : https://prove2.me/submissions/31fbcf38-39cf-406d-a298-4ea9c77deeca

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlace
import Theorems.hex_a9.hex_d9.Thm_GlobalTheory_ArchRec_Lift_phiFr_add
import Theorems.hex_18.hex_47.Thm_GlobalTheory_ArchRec_Lift_phiFr_mul
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_ArchRec_Lift_phiFr_smul
import Theorems.hex_1d.hex_0a.Thm_GlobalTheory_ArchRec_Lift_phiFr_sub
import Theorems.hex_8d.hex_d4.Thm_GlobalTheory_ArchRec_Lift_star_shift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.Lift
theorem solution {r s n : ℕ} {fr : Mn n} (h : IsUnit fr) (br : Bool) (e : Ix r s ≃ Fin n) (c : ℚ)
    {L : Set (Mn n)} (hL : phiFr fr br e '' upq r s = L) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {a : Mn n → Module.End ℂ U} (ha : IsUnitLieAct L a) :
    IsUAct (fun Z : Mat r s => a (phiFr fr br e Z) - ((c : ℂ) * Z.trace) • (1 : Module.End ℂ U)) := by
  have hm : ∀ Z ∈ upq r s, phiFr fr br e Z ∈ L := fun Z hZ => hL ▸ Set.mem_image_of_mem _ hZ
  refine ⟨fun X hX Y hY => ?_, fun t X hX => ?_, fun X hX Y hY => ?_, fun X hX x y => ?_⟩
  · rw [phiFr_add, ha.add _ (hm X hX) _ (hm Y hY), Matrix.trace_add, mul_add, add_smul]
    abel
  · rw [phiFr_smul, ha.smul _ _ (hm X hX), Matrix.trace_smul, smul_sub, smul_smul]
    congr 2
    rw [Complex.real_smul]; ring
  · rw [phiFr_sub, phiFr_mul h, phiFr_mul h, ha.lie _ (hm X hX) _ (hm Y hY), Matrix.trace_sub,
      Matrix.trace_mul_comm X Y, sub_self, mul_zero, zero_smul, sub_zero]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul,
      mul_comm ((c : ℂ) * X.trace) ((c : ℂ) * Y.trace)]
    abel
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, star_shift hX, ha.skew _ (hm X hX)]
    ring
