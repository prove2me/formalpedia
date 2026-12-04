-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DenseP.continuous_nuE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:39:51.030535+00:00
-- url     : https://prove2.me/submissions/62d1b579-3918-4231-bc57-79aed351f3bb

import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
import Definitions.hex_6d.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseB
import Theorems.hex_c8.hex_69.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_continuous_hpart
import Theorems.hex_4d.hex_fe.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_nU_mul_neg
import Theorems.hex_f7.hex_d7.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_continuous_nU
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.DenseP
theorem _root_.solution : Continuous (nuE (n := n)) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · show Continuous fun A => nU (hpart A)
    exact continuous_nU.comp continuous_hpart
  · show Continuous fun A : Matrix (Fin n) (Fin n) ℂ => (nU (hpart A))⁻¹
    have e : (fun A : Matrix (Fin n) (Fin n) ℂ => (nU (hpart A))⁻¹) = fun A => nU (-hpart A) := by
      funext A
      exact Matrix.inv_eq_right_inv (nU_mul_neg _)
    rw [e]
    exact continuous_nU.comp continuous_hpart.neg
end PositivityTheory.Rg.Sw.Glob.DenseP
