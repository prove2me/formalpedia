-- Prove2me | solution 2 for GlobalTheory.ThetaAllChar.isTheta_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:09.396631+00:00
-- url     : https://prove2.me/submissions/8c09bdc4-67be-4285-ad8f-867d42582828

import Mathlib
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_ThetaAllChar_isTheta_heis_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_FinTranslate_isThetaFunO_heisO
import Theorems.hex_66.hex_00.Thm_GlobalTheory_FinTranslate_symplOH_real_fin
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_4d.hex_ff.Thm_GlobalTheory_ThetaClosed_finPart_eInf_smul
import Theorems.hex_de.hex_85.Thm_GlobalTheory_ThetaClosed_infPart_one_sub_eInf_smul
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.ThetaAllChar
theorem _root_.solution (hψ : IsExpChar ψ) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (u : WO S T) :
    IsThetaFunO ψ S T (heisO ψ S T u f) := by
  have hr : (GlobalTheory.FinTranslate.eInf D • u : WO S T).map (finPart D) = 0 := by
    ext i j; exact GlobalTheory.ThetaClosed.finPart_eInf_smul (u i j)
  have hn : ((1 - GlobalTheory.FinTranslate.eInf D) • u : WO S T).map (infPart D) = 0 := by
    ext i j; exact GlobalTheory.ThetaClosed.infPart_one_sub_eInf_smul (u i j)
  have h := isTheta_heis_real hψ hr (GlobalTheory.FinTranslate.isThetaFunO_heisO hψ.1 hψ.2.1 hf hn)
  rwa [heisO_heisO, GlobalTheory.FinTranslate.symplOH_real_fin hn hr, ψ.map_zero_eq_one, one_smul, ← add_smul, add_sub_cancel,
    one_smul] at h
end GlobalTheory.ThetaAllChar
