-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.SmoothIntegrals.continuousOn_uOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:03:34.31151+00:00
-- url     : https://prove2.me/submissions/a4597c35-e138-4786-baac-a3cc3d11cf73

import Definitions.hex_f1.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothA
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Definitions.hex_da.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnInvReal
import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB
import Theorems.hex_5a.hex_d2.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_uOf_val
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Metric Set
open GlobalTheory.CuspRep
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
omit [IsTotallyComplex E]
namespace PositivityTheory.Rg.BcB.CG.SmoothIntegrals
theorem _root_.solution : ContinuousOn (uOf (E := E) (n := n)) (invSet E n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  show Continuous fun x : invSet E n => uOf x.1
  have hv : Continuous fun x : invSet E n => (Matrix.of x.1 : Matrix (Fin n) (Fin n) (Cinf E)) :=
    continuous_subtype_val
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ fun x : invSet E n => uOf x.1) = fun x => Matrix.of x.1 :=
      funext fun x => uOf_val x.2
    rw [e]
    exact hv
  · have e : (fun x : invSet E n => ((uOf x.1)⁻¹ : GL (Fin n) (Cinf E)).val) =
        fun x => Ring.inverse (Matrix.of x.1).det • (Matrix.of x.1).adjugate := funext fun x => by
      rw [Matrix.coe_units_inv, uOf_val x.2, Matrix.inv_def]
    rw [e]
    refine Continuous.smul (M := Cinf E) ?_ (Continuous.matrix_adjugate hv)
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hu : IsUnit (Matrix.of x.1).det := (Matrix.isUnit_iff_isUnit_det _).1 x.2
    exact ContinuousAt.comp (f := fun x : invSet E n => (Matrix.of x.1).det) (g := Ring.inverse)
      (NormedRing.inverse_continuousAt (R := Cinf E) hu.unit) (Continuous.matrix_det hv).continuousAt
end PositivityTheory.Rg.BcB.CG.SmoothIntegrals
