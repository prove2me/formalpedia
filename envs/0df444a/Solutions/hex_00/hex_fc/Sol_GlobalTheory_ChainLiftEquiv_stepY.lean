-- Prove2me | solution 1 for GlobalTheory.ChainLiftEquiv.stepY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:03.368434+00:00
-- url     : https://prove2.me/submissions/ef1a8707-bd8a-4601-a8ce-552c7142ed27

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_56.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftLowestKTypeCompatibility
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftTranslateOfKernelFixed
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActions
import Theorems.hex_0b.hex_ee.Thm_GlobalTheory_ChainLiftEquiv_multT_left
import Theorems.hex_75.hex_03.Thm_GlobalTheory_ChainLiftEquiv_step
import Theorems.hex_ff.hex_36.Thm_GlobalTheory_ChainLiftEquiv_smul_eq_of
import Theorems.hex_61.hex_42.Thm_GlobalTheory_ChainLiftEquiv_meas_chain
import Theorems.hex_b4.hex_6c.Thm_GlobalTheory_ChainLiftEquiv_exists_shift
import Theorems.hex_89.hex_a4.Thm_Formalism_IndefR_Lev_levChi_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bf.hex_fc.Thm_GlobalTheory_FiniteFock_om_pureTensorO_of_finite
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_4e.hex_c5.Thm_GlobalTheory_T_stepVector_lift_pair_flagLevel_realized_chain
import Theorems.hex_04.hex_19.Thm_GlobalTheory_ThetaProjEquiv_integral_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainLiftEquiv
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.ChainLiftEquiv
theorem _root_.solution (h : R.toLevCh.Is A.μ0) (hM : R.IsModels) (hC : R.IsChain) (t : T0) (k : ℕ) (hk : k + 1 < D.R.m)
    (hS : SchurMult R.θ (R.MY k) (levS _ (R.βY k) (R.datYt t k R.triv)) (levChi _ (R.βY k) (R.datYt t k R.triv))
      (R.νY t k) (R.fdY t k)) (g0 : G0 R.Pg D.R.r) (κ : GA D (Yc D k)) (κ' : GA D (Yc D (k + 1)))
    (hκ : IsLevelLift (Yc D k) (R.βY k) (R.datYt t k R.triv) g0 κ)
    (hκ' : IsLevelLift (Yc D (k + 1)) (R.βY (k + 1)) (R.datYt t (k + 1) R.triv) g0 κ') (u u' : R.CC t (k + 1))
    (hu : IsShift R t (k + 1) κ' u u') : IsShift R t k κ (R.ioY t k u) (R.ioY t k u') := by
  have hm := meas_chain R hM.νY hM.νY' t k (Nat.lt_of_succ_lt hk)
  have hm' := meas_chain R hM.νY hM.νY' t (k + 1) hk
  have ha := inv_ne_zero (levChi_ne_zero (V := Yc D k) (β := R.βY k) (flagL (R.datYt t k R.triv)) κ)
  have hv := smul_eq_of ha (GlobalTheory.T.stepVector_lift_pair_flagLevel_realized_chain R h hM.inf hC.ωY hC.vY t k hk g0 κ κ' hκ hκ')
  have hpt := GlobalTheory.FiniteFock.om_pureTensorO_of_finite R.ψ R.θ (Yc D k) (Yc D (k + 1)) _ _ (R.ωY t k) hM.inf (hC.ωY t k hk)
    _ _ _ _ _ (hC.ptY t k hk) κ hκ.1 κ' hκ'.1 _ hv
  exact step R.ψ R.θ hM.inf _ _ (R.ωY t k) (hC.ωY t k hk) (R.MY k) _ _ (R.ptY t k) (hC.ptY t k hk) (R.ItY k) (hC.ItY t k hk).ne
    (R.νY t k) (R.fdY t k) hm.1 hm.2 hS (R.νY t (k + 1)) (R.fdY t (k + 1)) (R.CC t (k + 1))
    (fun F => multT_left R.θ (R.MY (k + 1)) _ _ F.1 F.2) (R.ioY t k) (hC.ioY t k (Nat.lt_sub_of_add_lt hk)) κ κ' _ _ ha hpt
    (GlobalTheory.ThetaProjEquiv.integral_shift _ (R.βY (k + 1)) (R.datYt t (k + 1) R.triv) g0 κ' hκ' _ hm'.1 _ hm'.2)
    (exists_shift R hM.inf t k g0 κ hκ) u u' hu
end GlobalTheory.ChainLiftEquiv
