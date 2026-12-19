-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.commute_uC_finRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T03:04:55.777194+00:00
-- url     : https://prove2.me/submissions/7a93cd6a-b6ce-4f5b-8e5a-b296ac75f6b2

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_6e.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_ZSpec
import Definitions.hex_e3.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_HkApply
import Definitions.hex_98.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandOps
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_DatBasics
import Definitions.hex_47.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompBound
import Definitions.hex_43.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompShift
import Definitions.hex_8c.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompCap
import Definitions.hex_71.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompHecke
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CommuteCenterRtInfGL
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_91.hex_52.Thm_GlobalTheory_BesselChar_StrictUp_mul_left
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CuspRep_lie_rt_fin
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_c5.hex_15.Thm_UpperTheory_V_Cm_adjoin_genC
import Theorems.hex_e1.hex_87.Thm_UpperTheory_V_Cm_uC_genC
import Theorems.hex_ca.hex_9a.Thm_UpperTheory_V_TR_lie_rt_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep PositivityTheory.Rg.Fx UpperTheory.V.Cm GroundTheory.Automorphic
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} {S : Set (Pl E)}
namespace UpperTheory.ConvolutionTheory.BW
theorem _root_.solution (u : UC E n) (k : GL (Fin n) (Af E)) : Commute (uC E n u) (finRep E n k) := by
  have hu : u ∈ Algebra.adjoin ℂ {x : UC E n | ∃ τ i j, x = genC τ i j} := by rw [adjoin_genC]; trivial
  refine Algebra.adjoin_induction (p := fun x _ => Commute (uC E n x) (finRep E n k)) ?_
    (fun r => by rw [AlgHom.commutes]; exact Algebra.commutes r _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact hx.add_left hy)
    (fun _ _ _ _ hx hy => by rw [map_mul]; exact hx.mul_left hy) hu
  rintro _ ⟨τ, i, j, rfl⟩
  have h : ∀ i j x, Commute (lieS E n i j x) (finRep E n k) := fun i j x => lie_rt_fin _ k
  rw [uC_genC]
  exact ((h i j _).sub_left ((h i j _).smul_left _)).smul_left _
end UpperTheory.ConvolutionTheory.BW
