-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.tableDegreeThreeBase.inner_chL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:11:47.778145+00:00
-- url     : https://prove2.me/submissions/eeb0acb2-1a0e-439e-b167-d75f451bdcf4

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariantStatement
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodicStatement
import Definitions.hex_73.hex_70.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TableDegreeThreeBase
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.tableDegreeThreeBase
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]
variable (ψ : AddChar (Ad E) ℂ) (hψ : StdPsi ψ)
namespace PositivityTheory.AdelicQuotientData.tableDegreeThreeBase
theorem _root_.solution (u : (ι → Ad E) → ℂ) (hu : Per (ratV E ι) u) (ξ : ι → E) :
    ⟪chL ψ hψ ξ, ContinuousMap.toLp 2 (nu E ι) ℂ (lift u hu)⟫_ℂ = avg (ratV E ι) (fun x => ψ (-dot ξ x) * u x) := by
  rw [chL, ch, inner_lift]
  congr 1
  funext x
  rw [conj_psi hψ, mul_comm]
end PositivityTheory.AdelicQuotientData.tableDegreeThreeBase
