-- Prove2me | solution 1 for GlobalTheory.LocalUnitaryL2.continuous_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:36.055397+00:00
-- url     : https://prove2.me/submissions/7225031c-4ef0-4ba3-90a8-7f6493d160a3

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_81.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2Statement
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_8c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalUnitaryActionPreserves
import Theorems.hex_30.hex_ab.Thm_GlobalTheory_LocalUnitaryL2_continuous_prj
import Theorems.hex_e6.hex_e9.Thm_GlobalTheory_LocalUnitaryL2_sb_box
import Theorems.hex_dc.hex_1a.Thm_GlobalTheory_LocalUnitaryL2_mem_box_self
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_LocalUnitaryL2_isOpen_box
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_10.hex_8f.Thm_GlobalTheory_ThetaTransformMeas_continuous_of_mem_schA
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun MeasureTheory Topology
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocalUnitaryL2
open Filter
open scoped ENNReal NNReal
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
attribute [local instance] GlobalTheory.LocalUnitaryL2.mA'
attribute [local instance] GlobalTheory.LocalUnitaryL2.bA'
attribute [local instance] GlobalTheory.LocalUnitaryL2.mV'
attribute [local instance] GlobalTheory.LocalUnitaryL2.bV'
variable (v : Pl F) (r : (κ → AF F) → ℂ)
  (hr : ∀ x z, At (evFin F v) z → r (x + z) = r x)
  (hS : ∀ ψ ∈ SB (κ → Fv F v), tens (evFin F v) ψ r ∈ schA F κ)
include hS
namespace GlobalTheory.LocalUnitaryL2
theorem _root_.solution : Continuous r := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hc := GlobalTheory.ThetaTransformMeas.continuous_of_mem_schA F (hS _ (sb_box v (prj v x₀)))
  refine hc.continuousAt.congr ?_
  filter_upwards [(continuous_prj v).continuousAt.preimage_mem_nhds
    ((isOpen_box v (prj v x₀)).mem_nhds (mem_box_self v _))] with x hx
  show (box v (prj v x₀)).indicator (1 : (κ → Fv F v) → ℂ) (fun i => evFin F v (x i)) * r x = r x
  rw [Set.indicator_of_mem (show (fun i => evFin F v (x i)) ∈ box v (prj v x₀) from hx), Pi.one_apply, one_mul]
end GlobalTheory.LocalUnitaryL2
