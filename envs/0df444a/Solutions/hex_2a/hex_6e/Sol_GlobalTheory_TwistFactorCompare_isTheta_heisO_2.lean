-- Prove2me | solution 2 for GlobalTheory.TwistFactorCompare.isTheta_heisO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:42:11.132492+00:00
-- url     : https://prove2.me/submissions/ff935a89-10e2-48e2-a838-bd2cc8b58b82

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_FinTranslate_isTheta_heisO_fin
import Theorems.hex_32.hex_73.Thm_GlobalTheory_FinTranslate_symplOH_fin_real
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_OrientedHeis_symplOH_fin_real
import Theorems.hex_01.hex_a1.Thm_GlobalTheory_ThetaSpace_exists_fin_add_real
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_ef.hex_b4.Thm_GlobalTheory_WeilVacMove_isTheta_heisO_real
import Theorems.hex_15.hex_61.Thm_GlobalTheory_WeilVacMove_symplOH_fin_real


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
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (w : WO S T) :
    IsThetaFunO ψ S T (heisO ψ S T w f) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_fin_add_real w
  have h := GlobalTheory.FinTranslate.isTheta_heisO_fin hψ.1 hu (WeilVacMove.isTheta_heisO_real hψ hv hf)
  rwa [WeilVacMove.heisO_heisO, (WeilVacMove.symplOH_fin_real S T u v hu hv).1, AddChar.map_zero_eq_one,
    one_smul] at h
end GlobalTheory.TwistFactorCompare
