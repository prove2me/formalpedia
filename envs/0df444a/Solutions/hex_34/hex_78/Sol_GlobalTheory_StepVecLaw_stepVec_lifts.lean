-- Prove2me | solution 1 for GlobalTheory.StepVecLaw.stepVec_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:16:56.690985+00:00
-- url     : https://prove2.me/submissions/95681cc7-6e28-4fca-a9e6-806f4697e7f7

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_8e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsThetaStatement
import Definitions.hex_6b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmulStatement
import Definitions.hex_5f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigenOfLocalComponentsFiniteAdelicPairStatement
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHomLatticeIffFrameStabilizerActMemStatement
import Definitions.hex_b3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentComponentMemFrameStabilizerStatement
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralUnitDeterminantAtIdempotentResidueStatement
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorFixesLatticeVacuumNonsplitUnramifiedStatement
import Definitions.hex_28.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOverStatement
import Definitions.hex_b5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlaceDatumBlockTriangularMoveStatement
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistPlaceDatumParabolicMoveStatement
import Definitions.hex_6c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductionsStatement
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleCharRestrictLocalUnitsResidueCharStatement
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifiStatement
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersUnramifiedOffLevelPlacesStatement
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Theorems.hex_aa.hex_cf.Thm_GlobalTheory_StepVecLaw_step_law
import Theorems.hex_ad.hex_c4.Thm_GlobalTheory_StepVecLaw_levRes_chrStep
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_7c.hex_76.Thm_GlobalTheory_T_levelCharacters_unramified_off_levelPlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepVecLaw
open GlobalTheory.StepLaw
variable {D : D7}
open Formalism.IndefR.Mult
namespace GlobalTheory.StepVecLaw
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.models_inf → R.chain_ωY → R.chain_vY → ∀ t k, k + 1 < D.R.m → ∀ (g0 : G0 R.Pg D.R.r) κ κ', IsLevelLift (Yc D k) (R.βY k) (R.datYt t k R.triv) g0 κ → IsLevelLift (Yc D (k + 1)) (R.βY (k + 1)) (R.datYt t (k + 1) R.triv) g0 κ' → (levChi _ (R.βY k) (flagL (R.datYt t k R.triv)) κ)⁻¹ • R.ωY t k (κ, κ') (R.vY t k) = (levChi _ (R.βY (k + 1)) (flagL (R.datYt t (k + 1) R.triv)) κ')⁻¹ • R.vY t k := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R hL _ hω hv t k hk g0 κ κ' hκ hκ'
  have hk' : k < D.R.m := Nat.lt_of_succ_lt hk
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := levRes_chrStep hL t ⟨k, hk'⟩
  obtain ⟨c, hc⟩ := hL.βY k hk'
  obtain ⟨c', hc'⟩ := hL.βY (k + 1) hk
  refine step_law (hω t k hk) (D.sp.Y_sig _) (D.sp.Y_sig _) (GlobalTheory.Chain.VacVec.cart_isCartanInv (R.MY k))
    (GlobalTheory.Chain.VacVec.cart_isCartanInv (R.MY (k + 1)))
    (GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hL.βY k hk'))
    (GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hL.βY (k + 1) hk)) hc.1 hc'.1 (r_le_Y k) (r_le_Y (k + 1)) ?_ ?_
    (GlobalTheory.T.levelCharacters_unramified_off_levelPlaces D T0 _ _ hL t).1 (hv t k hk) (fun PP hP => ⟨a1 PP hP, b1 PP hP⟩) (fun PP hP => ⟨a2 PP hP, b2 PP hP⟩) a3 b3 hκ hκ'
  · rw [D.sp.Y_rank _ (min_le_right _ _), min_eq_left hk'.le]; rfl
  · rw [D.sp.Y_rank _ (min_le_right _ _), min_eq_left hk.le]; rfl
end GlobalTheory.StepVecLaw
