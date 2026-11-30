-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kgA_kgR_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:58:40.483511+00:00
-- url     : https://prove2.me/submissions/2686bf49-7027-4d04-81f1-cadb7a4fb6af

import Definitions.hex_1e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCoordAtEmbOfNe
import Definitions.hex_20.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgLieOpComm
import Theorems.hex_d6.hex_e5.Thm_PositivityTheory_Rg_Cz_kgA_apply
import Theorems.hex_15.hex_32.Thm_PositivityTheory_Rg_Cz_kgR_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (π : CuspSub E a) (Ξ : AlgRep E a) (σ : ℝ)
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (X Y : Lie E a) : Commute (kgA π Ξ σ X) (kgR π Ξ σ Y) := by
  have h : Commute ((lieOp π X).rTensor (Fin Ξ.d → ℂ) : Module.End ℂ (π.V ⊗[ℂ] (Fin Ξ.d → ℂ)))
      ((Matrix.toLin' (Ξ.dmat Y)).lTensor π.V) := by
    show _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  rw [kgA_apply, kgR_apply]
  refine Commute.add_left ?_ ?_
  · refine Commute.add_right h ?_
    exact (Commute.one_right _).smul_right _
  · exact (Commute.one_left _).smul_left _
end PositivityTheory.Rg.Cz
