-- Prove2me | solution 2 for GlobalTheory.TwistFactorCompare.theta_eq_zero_of_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:42:05.080367+00:00
-- url     : https://prove2.me/submissions/9f75cdac-ac94-458c-b349-852503a0d0c9

import Mathlib
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTwistColumns
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_f4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLaws
import Definitions.hex_56.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilRepRationalPointsThetaFunctionsFock
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicThetaConstants
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Theorems.hex_11.hex_6d.Thm_GlobalTheory_TwistFactorCompare_exists_fin_add_real
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_32.hex_73.Thm_GlobalTheory_FinTranslate_symplOH_fin_real
import Theorems.hex_f2.hex_98.Thm_GlobalTheory_Ker_HatLat_exists_mod
import Theorems.hex_9d.hex_df.Thm_GlobalTheory_Ker_HatLat_exists_nsmul_mem_open
import Theorems.hex_9d.hex_12.Thm_GlobalTheory_Ker_HatLat_exists_rat
import Theorems.hex_b7.hex_6e.Thm_GlobalTheory_Ker_HatLat_inf_eq_zero_of_mem
import Theorems.hex_4a.hex_af.Thm_GlobalTheory_Ker_HatLat_smul_mem_tens
import Theorems.hex_da.hex_87.Thm_GlobalTheory_Ker_HatLat_tens_den
import Theorems.hex_6f.hex_bc.Thm_GlobalTheory_Ker_HatLat_tens_fg
import Theorems.hex_b6.hex_0c.Thm_GlobalTheory_Ker_ZakEx_stdL_full
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_OrientedHeis_symplOH_fin_real
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_SW_TensLat_smul_mem_tens
import Theorems.hex_d2.hex_7d.Thm_GlobalTheory_SW_TensLat_tens_fg
import Theorems.hex_01.hex_a1.Thm_GlobalTheory_ThetaSpace_exists_fin_add_real
import Theorems.hex_7e.hex_43.Thm_GlobalTheory_ThetaSpace_isFinPt_nsmul
import Theorems.hex_c8.hex_fa.Thm_GlobalTheory_ThetaSpace_isRealPt_sub
import Theorems.hex_7e.hex_74.Thm_GlobalTheory_ThetaSpace_stdL_full
import Theorems.hex_15.hex_61.Thm_GlobalTheory_WeilVacMove_symplOH_fin_real
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistFactorCompare
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open GlobalTheory.Ker GlobalTheory.Ker.HatLat GlobalTheory.ThetaSpace
open scoped TensorProduct
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.TwistFactorCompare
theorem _root_.solution {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (h0 : ∀ w, IsRealPt w → f w = 0) :
    f = 0 := by
  have hΛ := stdL_full D.host.E S.rank
  have hL := stdL_full D.host.E T.rank
  have hO : ∀ c : 𝓞 D.host.F, ∀ y ∈ GlobalTheory.SW.tens (GlobalTheory.SW.stdL D.host.E S.rank) (GlobalTheory.SW.stdL D.host.E T.rank),
      (c : D.host.F) • y ∈ GlobalTheory.SW.tens (GlobalTheory.SW.stdL D.host.E S.rank) (GlobalTheory.SW.stdL D.host.E T.rank) := fun c y hy =>
    smul_mem_tens _ _ (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) c) hy
  obtain ⟨U, hU, hl⟩ := hf.level
  obtain ⟨N, hN, hNU⟩ := exists_nsmul_mem_open (F := D.host.F) (tens_fg _ _ hΛ.1 hL.1) U hU
  funext w
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_fin_add_real w
  obtain ⟨y, hy⟩ := exists_rat (F := D.host.F) (tens_den _ _ hΛ.2 hL.2) hu
  obtain ⟨y', -, u', hu', e⟩ := exists_mod hO hN hy
  have hfin : IsFinPt (S := S) (T := T) (N • u') := isFinPt_nsmul (inf_eq_zero_of_mem (F := D.host.F) hu') N
  have hr0 : IsRealPt (ratW T S (y + y')ᵀ - finW S T (y + y')) := by
    funext a k
    show finPart D (incA D ((y + y') k a) - finW S T (y + y') a k) = 0
    rw [RingHom.map_sub]
    exact sub_eq_zero.2 rfl
  have hr := isRealPt_sub hv hr0
  have e0 : finW S T (y + y') = fT D.host.F 1 y + fT D.host.F 1 y' := (fT D.host.F 1).map_add y y'
  have e1 : u + v = ratW T S (y + y')ᵀ + ((v - (ratW T S (y + y')ᵀ - finW S T (y + y'))) + N • u') := by
    rw [e0, sub_eq_iff_eq_add.1 e]
    abel
  have e2 := congrFun (hl _ (hNU u' hu') hfin) (v - (ratW T S (y + y')ᵀ - finW S T (y + y')))
  rw [h0 _ hr] at e2
  unfold heisO at e2
  rw [(WeilVacMove.symplOH_fin_real S T _ _ hfin hr).2, AddChar.map_zero_eq_one, one_mul] at e2
  rw [e1, hf.quasi, e2, mul_zero, Pi.zero_apply]
end GlobalTheory.TwistFactorCompare
