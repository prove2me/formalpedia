-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.SliceClasses.uC_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:28:34.194968+00:00
-- url     : https://prove2.me/submissions/7dc65288-208f-4d19-822b-302d8f435a9b

import Definitions.hex_a3.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_IntegrableChart
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_GoodSmul
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_a9.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CuspUmg
import Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
import Definitions.hex_99.hex_73.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceBig
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_59.hex_bd.Thm_P2M_UpperTheory_V_Cm_uC__C_38740bdf964e
import Theorems.hex_06.hex_58.Thm_UpperTheory_ConvolutionTheory_BW_SliceClasses_Cls_lieD_avg
import Theorems.hex_66.hex_53.Thm_UpperTheory_ConvolutionTheory_BW_ctOps
import Theorems.hex_c5.hex_15.Thm_UpperTheory_V_Cm_adjoin_genC
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CuspRep.lie_apply



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.V.Cm
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ} {S : Set (Pl E)}
namespace UpperTheory.ConvolutionTheory.BW.SliceClasses
theorem _root_.solution (b : Blo S r) (t : ℝ) {φ : Sm E (r + s)} (hφ : Umg φ) (u : UC E (r + s)) :
    (uC E (r + s) u ⟨_, big_mem_Sm b t hφ⟩).1 = big s b.f.1 t (uC E (r + s) u φ).1 := by
  obtain ⟨F, hF, -, -, hu⟩ := ctOps E r s φ hφ
  have h : ∀ X, ιC E (r + s) X ∈ passAlg b s t := fun X F G hF hG => by
    funext g
    rw [uC_ιC, lie_apply, hG]
    exact (cls b s t).lieD_avg hF X g
  have hT : (⊤ : Subalgebra ℂ (UC E (r + s))) ≤ passAlg b s t := by
    rw [← adjoin_genC]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨τ, i, j, rfl⟩
    exact (passAlg b s t).smul_mem ((passAlg b s t).sub_mem (h _) ((passAlg b s t).smul_mem (h _) _)) _
  have := hT (x := u) trivial F ⟨_, big_mem_Sm b t hφ⟩ ⟨φ, hφ, hF⟩ (by rw [hF]; rfl)
  rw [this, hu]
  rfl
end UpperTheory.ConvolutionTheory.BW.SliceClasses
