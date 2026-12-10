-- Prove2me | solution 1 for GlobalTheory.PairLift.inputs_of_chosenSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:32.827601+00:00
-- url     : https://prove2.me/submissions/ace870a9-1f96-4e4a-b5de-2d5ee51e2c61

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_3d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsAreCoverDiscreteSeriesOfHarishChandra
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GkMapCuspFormsExtendsToSmoothVectorsStatement
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftCuspFormAutomorphicSmoothModerateGrowth
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersRealPlaces
import Definitions.hex_d2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstantTermLiftIsotropicSubspaceStatement
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Definitions.hex_26.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaPairAnalyticHypothesesOfDiscreteSeries
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_c9.hex_60.Thm_GlobalTheory_Chain_LiftReg_liftProps_obj
import Theorems.hex_f5.hex_c5.Thm_GlobalTheory_CompactFockAction_compactFockAll
import Theorems.hex_47.hex_74.Thm_GlobalTheory_CoverModel_bridge
import Theorems.hex_a4.hex_13.Thm_GlobalTheory_CoverModel_modelsAreCoverSeries_all
import Theorems.hex_54.hex_45.Thm_GlobalTheory_FockDensity_fockDense
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_27.hex_17.Thm_GlobalTheory_LieScalar_lieFockAll
import Theorems.hex_74.hex_38.Thm_GlobalTheory_T_constantTermLift_isotropicSubspace
import Theorems.hex_c0.hex_9f.Thm_GlobalTheory_T_gkMapCuspForms_extends_to_smoothVectors
import Theorems.hex_a2.hex_4e.Thm_GlobalTheory_VacuumCharacter_vacChar
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PairLift
namespace GlobalTheory.PairLift
theorem _root_.solution :
    GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay →
      GlobalTheory.Published.CasselmanWallach → ∀ (D : D7) (X : ProvA), ChosenSeries X → Inputs D X := by
  intro hDS hHC hDec hCW D X hX
  exact
    { chosen := hX
      hc := hHC
      decay := hDec
      bridge := GlobalTheory.CoverModel.modelsAreCoverSeries_all hDS hHC D
      vacChar := GlobalTheory.VacuumCharacter.vacChar D
      lie := GlobalTheory.LieScalar.lieFockAll D
      cpt := GlobalTheory.CompactFockAction.compactFockAll D
      dense := GlobalTheory.FockDensity.fockDense D
      laws := GlobalTheory.Chain.LiftReg.liftProps_obj hDec D
      const := GlobalTheory.T.constantTermLift_isotropicSubspace D
      ext := GlobalTheory.T.gkMapCuspForms_extends_to_smoothVectors hHC hCW D }
end GlobalTheory.PairLift
