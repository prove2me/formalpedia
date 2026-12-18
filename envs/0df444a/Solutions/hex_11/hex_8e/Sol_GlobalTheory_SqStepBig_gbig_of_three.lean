-- Prove2me | solution 1 for GlobalTheory.SqStepBig.gbig_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:09:16.146016+00:00
-- url     : https://prove2.me/submissions/eb0bfdc0-9099-417b-9313-fe1f3fd327b9

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownRight
import Definitions.hex_13.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStepFactorRatioUnitGaussSumQuotientStatement
import Definitions.hex_79.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialHeckeLFunctionSquareEqPrimitiveStatement
import Definitions.hex_b1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorOfStageTriangleStatement
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpaceStatement
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplitStatement
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_5f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealEmbeddingsSharedBaseTowerStage
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageFitFactorStatement
import Definitions.hex_f8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsTripleCoherence
import Definitions.hex_b7.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsTwoTriplesAgreeStatement
import Definitions.hex_13.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHyperbolicPlaneRescaleRebasis
import Definitions.hex_82.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualOrientedModelConjugateHermitianStatement
import Definitions.hex_c5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualOrientedModelScaledSkewHermitian
import Definitions.hex_32.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureRigidificationsStatement
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuRatioValuesRootsOfUnity
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_1a.hex_99.Thm_Formalism_MainNotions_G_Joints_F6_c3
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SqStepBig
open GlobalTheory.Square
namespace GlobalTheory.SqStepBig
theorem _root_.solution {Q1 Q2 Q3 Q : GP} (h1 : GBig Q1) (h2 : GBig Q2) (h3 : GBig Q3)
    (H : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} (G : GridData Lc sc) (μ₀ : T) (C x b : ℝ),
      Q1 G μ₀ C x b → Q2 G μ₀ C x b → Q3 G μ₀ C x b → Q G μ₀ C x b) : GBig Q := by
  obtain ⟨a1, h1⟩ := h1
  obtain ⟨a2, h2⟩ := h2
  obtain ⟨a3, h3⟩ := h3
  refine ⟨max a1 (max a2 a3), fun ε CF hCF => ?_⟩
  obtain ⟨c1, x1, g1⟩ := h1 ε CF (le_trans (le_max_left _ _) hCF)
  obtain ⟨c2, x2, g2⟩ := h2 ε CF (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCF)
  obtain ⟨c3, x3, g3⟩ := h3 ε CF (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hCF)
  refine ⟨max c1 (max c2 c3), max x1 (max x2 x3), fun C hC D large₂ hε hx hR T Lc μ₀ hμ G => H G μ₀ C _ _ ?_ ?_ ?_⟩
  · exact g1 C (le_trans (le_max_left _ _) hC) D large₂ hε (le_trans (le_max_left _ _) hx) hR T Lc μ₀ hμ G
  · exact g2 C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) D large₂ hε
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hR T Lc μ₀ hμ G
  · exact g3 C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC) D large₂ hε
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx) hR T Lc μ₀ hμ G
end GlobalTheory.SqStepBig
