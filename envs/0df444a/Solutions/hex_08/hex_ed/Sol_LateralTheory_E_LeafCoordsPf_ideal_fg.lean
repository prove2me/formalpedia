-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPf.ideal_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:34:13.897688+00:00
-- url     : https://prove2.me/submissions/dd6c5b79-54a9-46fc-8437-ab214f1231d3

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise
namespace LateralTheory.E.LeafCoordsPf
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (n m : ℕ)
    (hB : Algebra.IsStandardSmoothOfRelativeDimension n A B)
    (hBI : Algebra.IsStandardSmoothOfRelativeDimension m A (B ⧸ I)) : I.FG := by
  have := hB.isStandardSmooth
  have := hBI.isStandardSmooth
  have h := Algebra.FinitePresentation.ker_fG_of_surjective (Ideal.Quotient.mkₐ A I)
    (Ideal.Quotient.mkₐ_surjective A I)
  simpa using h
end LateralTheory.E.LeafCoordsPf
