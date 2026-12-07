-- Prove2me | solution 1 for GlobalTheory.PairLift.liftsCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:36:03.513004+00:00
-- url     : https://prove2.me/submissions/30ec8672-b2b3-47ae-a3fa-eedaf72e748d

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockInUnitarySStatement
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembersStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_16.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelConjugateTransferStatement
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartanStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacterStatement
import Definitions.hex_d2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransportStatement
import Definitions.hex_b7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjWeilDatumExchangedPairStatement
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijectionStatement
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwineStatement
import Definitions.hex_3c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFockStatement
import Definitions.hex_99.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOfVanishOnFockStatement
import Definitions.hex_0e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftsCuspidalOfLowerTowerLiftsVanishStatement
import Definitions.hex_a2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairThetaLiftFactorsThroughIntertwinerStatement
import Definitions.hex_c7.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsAddBlockArrowStatement
import Definitions.hex_79.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrowStatement
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrowsStatement
import Definitions.hex_61.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrowsStatement
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Theorems.hex_04.hex_cc.Thm_GlobalTheory_PairLift_cuspAlong_of_pairLifts
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_T_lowerTowerLiftsVanish_of_vanish_on_fock
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_T_lowerTowerLifts_vanish_on_fock
import Theorems.hex_00.hex_f0.Thm_GlobalTheory_T_pairThetaLift_factors_through_intertwiner
import Theorems.hex_c8.hex_8f.Thm_GlobalTheory_T_thetaLifts_cuspidal_of_lower_tower_lifts_vanish


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PairLift
variable {D : D7} {θ : InfFam D}
variable {ψ : AddChar (AF D.host.F) ℂ} {ε : Bool} {S T : Node D}
namespace GlobalTheory.PairLift
theorem _root_.solution (X : ProvA) (hX : GlobalTheory.Chain.RealIt.ChosenSeries X) (h3 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisUpDownLine X)
    (h4 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFourth X) (h5 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFifth X) (hH : GlobalTheory.Published.HarishChandraModules)
    (hC : GlobalTheory.Published.CuspRapidDecay) (hB : ∀ D, GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.ModelsAreCoverSeries D)
    (hV : ∀ D, GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.VacChar D) (hL : ∀ D, LieFockAll D) (hK : ∀ D, CompactFockAll D) (hD : ∀ D, FockDense D)
    (hP : ∀ D, GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.LiftProps D) (hT : ∀ D, GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.TowerConstTerm D)
    (hE : ∀ D, GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.GKExtension D) : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal := by
  intro D hS G₀ _ _ Pl0 T A Ks _ _ _ R G hR hG
  have I : Inputs D X := ⟨hX, hH, hC, hB D, hV D, hL D, hK D, hD D, hP D, hT D, hE D⟩
  exact cuspAlong_of_pairLifts h3 h4 h5
    (GlobalTheory.T.pairThetaLift_factors_through_intertwiner D X I (GlobalTheory.T.thetaLifts_cuspidal_of_lower_tower_lifts_vanish D X I (GlobalTheory.T.lowerTowerLiftsVanish_of_vanish_on_fock D X I (GlobalTheory.T.lowerTowerLifts_vanish_on_fock D X I)))) hS hR hG
end GlobalTheory.PairLift
