-- Prove2me | solution 1 for UpperTheory.Lit.HoweDuality.twisted_theta_kernel_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T03:35:07.79091+00:00
-- url     : https://prove2.me/submissions/f9b81536-98bf-44fe-ae74-60e99c5c58ff

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_ac.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_HoweDualityUnramifiedAllPlaces
import Definitions.hex_cc.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedThetaKernelCondition
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_ad.hex_c6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GlobalHoweTransferRealPlace
import Definitions.hex_33.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GlobalHoweTensorProductTransfer
import Definitions.hex_d7.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedThetaJetCondition
import Definitions.hex_15.hex_47.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_HoweSwap
import Theorems.hex_14.hex_d2.Thm_UpperTheory_Lit_HoweDuality_allV_alt
import Theorems.hex_9a.hex_2d.Thm_GlobalTheory_T_howeDuality_realPlaces_trivialChar_fockLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open scoped Matrix
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality
open GlobalTheory.HoweGlobalPair
namespace UpperTheory.Lit.HoweDuality
theorem _root_.solution : _root_.GlobalTheory.T.TwistedThetaKernelCondition := fun hR hP F E _ _ _ _ _ σ Bs a a' G Xc om om' _ R Rf hM N hN hne =>
  _root_.UpperTheory.Lit.HoweDuality.allV_alt hP F E σ Bs a a' G Xc om om' R Rf hM (GlobalTheory.T.howeDuality_realPlaces_trivialChar_fockLift hR F E σ Bs a a' G Xc om om' R Rf hM) N hN hne
end UpperTheory.Lit.HoweDuality
