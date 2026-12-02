-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hPlus_conj_eab051a74468
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:13:29.60206+00:00
-- url     : https://prove2.me/submissions/70ec0fdc-cde4-4ec7-ad88-be17f29ff57b

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_ad.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeConj
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_evalCone_conj_b3d7dd3e049d
import Theorems.hex_64.hex_94.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_conj_0f620ca98785
import Theorems.hex_81.hex_70.Thm_P2M_GroundTheory_Heights__Heights_vectorL2Norm_conj_a383f706a1f4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution {P : ArithVariety n} {D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P} (G : ChartForms D) (Γ : GenSystem P)
    (N : HermLine n) (hN : N.ConjInvariant) (w : Cone D.dims ℂ) (hw : BlockNonzero w) :
    hPlus G Γ N (fun o i ↦ starRingEnd ℂ (w o i)) = hPlus G Γ N w := by
  have hz : BlockNonzero (basePart₂ w) := fun k ↦ hw (some k)
  show N.metric (fun k i ↦ starRingEnd ℂ (basePart₂ w k i)) *
      l2Norm (fun i ↦ starRingEnd ℂ (newPart w i)) *
      Real.sqrt ((∑ c, ‖evalCone (fun k i ↦ starRingEnd ℂ (basePart₂ w k i)) (chartMonomial c G.d)‖ ^ 2) /
        den G Γ (fun k i ↦ starRingEnd ℂ (basePart₂ w k i))) = hPlus G Γ N w
  rw [hN _ hz, vectorL2Norm_conj, den_conj]
  simp only [evalCone_conj, Complex.norm_conj]
  rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
