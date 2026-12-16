-- Prove2me | solution 1 for GlobalTheory.ThetaRegularizationComparison.exists_haar_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:20.460612+00:00
-- url     : https://prove2.me/submissions/bfab0cc8-bab9-4883-81ca-3a7207f515d5

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedThetaIntegralValue
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularisingTranslateCombination
import Definitions.hex_a2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLatticeForMatchedFrames
import Definitions.hex_a0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteSupportMulLatticeStabilizerStatement
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigThetaKernelIntegrable
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSmul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.ThetaRegularizationComparison
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.ThetaRegularizationComparison
theorem _root_.solution (V : HSp D) (ν ν' : Measure (GA D V)) (h : ν.IsHaarMeasure) (h' : ν'.IsHaarMeasure) :
    ∃ s : NNReal, s ≠ 0 ∧ ν' = s • ν := by
  obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  exact ⟨Measure.haarScalarFactor ν' ν, (Measure.haarScalarFactor_pos_of_isHaarMeasure ν' ν).ne',
    Measure.isMulLeftInvariant_eq_smul ν' ν⟩
end GlobalTheory.ThetaRegularizationComparison
