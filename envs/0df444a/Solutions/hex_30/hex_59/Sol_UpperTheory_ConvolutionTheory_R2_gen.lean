-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:12:19.900107+00:00
-- url     : https://prove2.me/submissions/d8722a7a-55eb-40dd-9e86-5177c159a5ac

import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_ed.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsTer
import Theorems.hex_de.hex_f3.Thm_UpperTheory_ConvolutionTheory_R2_Gam_le
import Theorems.hex_be.hex_40.Thm_UpperTheory_ConvolutionTheory_R2_eq_top_of_nU_wW
import Theorems.hex_69.hex_5b.Thm_UpperTheory_ConvolutionTheory_R2_nU_rt_mem
import Theorems.hex_df.hex_09.Thm_UpperTheory_ConvolutionTheory_R2_wW_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F], St.Gen F := by
  intro F _ _
  refine ⟨eq_top_of_nU_wW _ (fun b => Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)) (Subgroup.subset_closure (Or.inr rfl)),
    le_antisymm ((Subgroup.closure_le _).2 ?_)
      (Gam_le _ (fun b => Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)) (Subgroup.subset_closure (Or.inr rfl)))⟩
  rintro _ (⟨b, rfl⟩ | rfl)
  exacts [nU_rt_mem b, wW_mem]
end UpperTheory.ConvolutionTheory.R2
