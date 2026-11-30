-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.gW_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:13:16.75915+00:00
-- url     : https://prove2.me/submissions/46973aee-a83e-49ff-ac0b-47ffa87bbf55

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
import Theorems.hex_22.hex_6d.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_toS_inj
import Theorems.hex_29.hex_0c.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_pr_ext
import Theorems.hex_5a.hex_36.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_wvec_ext
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution (n : ℕ) (U : Scheme.{0}ᵒᵖ) (x x' : ((W d R).obj (op (SimplexCategory.mk n))).obj U)
    (h : ∀ i, (gW d R).app U (((W d R).map (vtx n i).op).app U x) =
      (gW d R).app U (((W d R).map (vtx n i).op).app U x')) : x = x' := by
  have key : ∀ i, ghom ((cW x).obj i) (ofS (sW x)) = ghom ((cW x').obj i) (ofS (sW x')) := by
    intro i
    have := h i
    change toS (ghom ((cW (((W d R).map (vtx n i).op).app U x)).obj 0) (ofS (sW (((W d R).map (vtx n i).op).app U x)))) =
      toS (ghom ((cW (((W d R).map (vtx n i).op).app U x')).obj 0) (ofS (sW (((W d R).map (vtx n i).op).app U x')))) at this
    rw [cW_natn, cW_natn, sW_natn, sW_natn] at this
    exact toS_inj this
  have hs : ofS (sW x) = ofS (sW x') := by
    have := congrArg (fun φ => (φ.comp LaurentPolynomial.C).comp MvPolynomial.C) (key 0)
    simpa only [ghom_C, rhom, MvPolynomial.eval₂Hom_comp_C] using this
  have hobj : ∀ i, (cW x).obj i = (cW x').obj i := by
    intro i
    apply wvec_ext
    · have := congrArg (fun φ => φ (LaurentPolynomial.T 1)) (key i)
      simpa only [weighted_vector_laurent_eval_hom_T_one] using this
    · funext k
      have := RingHom.congr_fun (congrArg (fun φ => φ.comp LaurentPolynomial.C) (key i)) (MvPolynomial.X k)
      simpa only [ghom_C, rhom, MvPolynomial.eval₂Hom_X'] using this
  have hc : cW x = cW x' := ComposableArrows.ext hobj (fun _ _ => Subsingleton.elim _ _)
  have hs' : sW x = sW x' := by rw [← toS_ofS (sW x), hs, toS_ofS]
  exact pr_ext _ U x x' hc hs'
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
