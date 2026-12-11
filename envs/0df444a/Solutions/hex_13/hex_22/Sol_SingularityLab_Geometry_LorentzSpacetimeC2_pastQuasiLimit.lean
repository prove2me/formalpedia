-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.pastQuasiLimit
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:44:18.868731+00:00
-- url     : https://prove2.me/submissions/e5532330-68c2-44ea-b0be-16d68a4689bf

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.hex_66.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_08.hex_d6.Thm_SingularityLab_Geometry_C2ChartBall_first_exit
import Theorems.hex_3c.hex_1f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_CausIn_trans
import Theorems.hex_14.hex_44.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_uniform_charts
import Theorems.hex_61.hex_06.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isClosed_local_causIn
import Theorems.hex_f6.hex_99.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pwc2_restrict

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace PWC2

variable {Y : Type*} {Q Q' : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b : ℝ}

private theorem lt (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) : a < b := by
  induction h with
  | piece σ hσ _ => exact hQ _ _ _ hσ
  | trans _ _ h₁ h₂ => exact h₁.trans h₂



end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Generic continuity of a finite `PWC2` concatenation, assuming each piece is continuous. -/
private theorem pwc2_continuousOn {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ σ s t, Q σ s t → s < t)
    (hC : ∀ σ s t, Q σ s t → ContinuousOn σ (Icc s t))
    (h : PWC2 Q c a b) : ContinuousOn c (Icc a b) := by
  induction h with
  | piece σ hσ heq => exact (hC _ _ _ hσ).congr heq
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab : a ≤ b := h₁.lt hQ |>.le
    have hbd : b ≤ d := h₂.lt hQ |>.le
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact ih₁.union_of_isClosed ih₂ isClosed_Icc isClosed_Icc



/-- Continuity of one actual C² causal piece. -/
private theorem CCPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt



/-- A finite piecewise actual C² causal curve is continuous on its full closed parameter segment. -/
private theorem IsPWFutureCausalC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureCausalC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => CCPiece.continuousOn hσ) h

/-- Restrict a finite piecewise actual C² causal curve to a strictly shorter closed segment. -/
private theorem IsPWFutureCausalC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureCausalC2 c s t := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb







































variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

namespace PWC2



end PWC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}











/-- Global actual C² causal reachability is transitive, including its reflexive cases. -/
private theorem C2Caus.trans {x y z : X} (h₁ : S.C2Caus x y) (h₂ : S.C2Caus y z) :
    S.C2Caus x z := CausIn.trans h₁ h₂

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}





/-- Filter limits of actual locally related endpoints are still locally causally connected. -/
private theorem local_causIn_of_tendsto {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot] {u v : ι → X} {x y : X}
    (hu : Tendsto u F (𝓝 x)) (hv : Tendsto v F (𝓝 y))
    (h : ∀ᶠ i in F, u i ∈ K ∧ v i ∈ K ∧
      S.CausIn (chartBallSet e (e p) ro) (u i) (v i)) :
    x ∈ K ∧ y ∈ K ∧ S.CausIn (chartBallSet e (e p) ro) x y :=
  (isClosed_local_causIn hcmp hK hKU).mem_of_tendsto (hu.prodMk_nhds hv) h

/-- Actual finite piecewise causal segments in K yield an outer-ball connection of their
endpoint limits. Neither the limit connection's containment in K nor a global closed J⁺ is claimed. -/
private theorem local_causIn_of_segment_tendsto
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot] {c : ι → ℝ → X} {a b : ι → ℝ} {x y : X}
    (hx : Tendsto (fun i => c i (a i)) F (𝓝 x))
    (hy : Tendsto (fun i => c i (b i)) F (𝓝 y))
    (hc : ∀ᶠ i in F, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      ∀ t ∈ Icc (a i) (b i), c i t ∈ K) :
    x ∈ K ∧ y ∈ K ∧ S.CausIn (chartBallSet e (e p) ro) x y := by
  have hUR : chartBallSet e (e p) ri ⊆ chartBallSet e (e p) ro := by
    rcases hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
      hRO, hUO, hpU, hUR, hT, hlegal⟩
    exact hUR
  apply local_causIn_of_tendsto hcmp hK hKU hx hy
  filter_upwards [hc] with i hi
  have hab := hi.1.lt (fun _ _ _ hσ => hσ.1)
  refine ⟨hi.2 (a i) ⟨le_rfl, hab.le⟩, hi.2 (b i) ⟨hab.le, le_rfl⟩, Or.inr ?_⟩
  exact ⟨c i, a i, b i, hi.1, rfl, rfl, fun t ht => hUR (hKU (hi.2 t ht))⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace C2ChartBall







variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}



/-- Every closed ball strictly smaller than the inner radius is in the actual chart target. -/
private theorem closedBall_sub_target (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : Metric.closedBall (e p) r ⊆ e.target := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  intro y hy
  exact hD.1 (Metric.ball_subset_ball (hriro.trans hroρ) (Metric.closedBall_subset_ball hr hy))

/-- Finite-dimensional compactness is transferred through the actual chart inverse. -/
private theorem isCompact_CB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : IsCompact (CB e p r) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (closedBall_sub_target hcmp hr))

private theorem isCompact_SB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : IsCompact (SB e p r) :=
  (isCompact_sphere _ _).image_of_continuousOn (e.continuousOn_symm.mono
    (Metric.sphere_subset_closedBall.trans (closedBall_sub_target hcmp hr)))

private theorem isOpen_OB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : IsOpen (OB e p r) :=
  e.isOpen_inter_preimage Metric.isOpen_ball

private theorem OB_sub_CB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : OB e p r ⊆ CB e p r :=
  fun x hx => ⟨e x,Metric.ball_subset_closedBall hx.2,e.left_inv hx.1⟩

/-- The actual compact set lies inside the inner comparison domain. -/
private theorem CB_sub_inner (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : CB e p r ⊆ chartBallSet e (e p) ri := by
  rintro _ ⟨y,hy,rfl⟩
  have hyt := closedBall_sub_target hcmp hr hy
  refine ⟨e.map_target hyt,?_⟩
  change e (e.symm y) ∈ Metric.ball (e p) ri
  rw [e.right_inv hyt]
  exact Metric.closedBall_subset_ball hr hy

private theorem CB_sub_outer (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : CB e p r ⊆ chartBallSet e (e p) ro := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  exact (CB_sub_inner hcmp hr).trans hUR





private theorem not_mem_OB_of_SB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {x : X} (hx : x ∈ SB e p r) : x ∉ OB e p r := by
  obtain ⟨y,hy,rfl⟩ := hx
  intro h
  have h' := h.2
  change e (e.symm y) ∈ Metric.ball (e p) r at h'
  rw [e.right_inv (closedBall_sub_target hcmp hr (Metric.sphere_subset_closedBall hy))] at h'
  exact (Metric.mem_sphere.1 hy).not_lt (Metric.mem_ball.1 h')







/-- A last entry follows by reversing the real parameter; the spacetime time orientation
and causal definitions are unchanged. -/
private theorem last_entry (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {c : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (ha : c a ∉ OB e p r) (hb : c b ∈ OB e p r) :
    ∃ t ∈ Ico a b, c t ∈ SB e p r ∧ ∀ u ∈ Icc t b, c u ∈ CB e p r := by
  have hc' : ContinuousOn (fun u => c (-u)) (Icc (-b) (-a)) :=
    hc.comp continuous_neg.continuousOn fun u hu => ⟨by linarith [hu.2],by linarith [hu.1]⟩
  obtain ⟨t,ht,hS,hC⟩ := first_exit hcmp hr (neg_le_neg hab) hc'
    (by simpa using hb) (by simpa using ha)
  refine ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,hS,fun u hu => ?_⟩
  have h := hC (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  simpa using h









end C2ChartBall
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X}



namespace C2LocalChart
variable {p : X} (L : S.C2LocalChart p)











private theorem not_mem_OB_of_SB {r : ℝ} (hr : r < L.ri) {x : X}
    (hx : x ∈ L.SB r) : x ∉ L.OB r :=
  C2ChartBall.not_mem_OB_of_SB L.hcmp hr hx

end C2LocalChart





end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

private theorem past_exists_tendsto_in_compact
    {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    (𝒰 : Ultrafilter ι) {f : ι → Y} {K : Set Y} (hK : IsCompact K)
    (h : ∀ᶠ i in 𝒰, f i ∈ K) : ∃ z ∈ K, Tendsto f 𝒰 (𝓝 z) := by
  obtain ⟨z, hz, hle⟩ := hK.ultrafilter_le_nhds (𝒰.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact h)
  exact ⟨z, hz, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hle⟩

private theorem past_c2Caus_of_causIn {R : Set X} {u v : X}
    (h : S.CausIn R u v) : S.C2Caus u v := by
  rcases h with h | ⟨c, a, b, hc, hca, hcb, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, a, b, hc, hca, hcb, fun _ _ => mem_univ _⟩

/-- One incoming step: select a last entry in each original curve, compactify
its sphere points, then retain the actual future direction from the entry
limit to the current endpoint limit. -/
private theorem past_exists_entry_limit
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {ι : Type*} (𝒰 : Ultrafilter ι)
    {c : ι → ℝ → X} {a b t : ι → ℝ} {y : X}
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      a i ≤ t i ∧ t i ≤ b i)
    (hy : Tendsto (fun i => c i (t i)) 𝒰 (𝓝 y))
    (hyO : y ∈ C2ChartBall.OB e p r)
    (hex : ∀ᶠ i in 𝒰,
      ∃ s ∈ Icc (a i) (t i), c i s ∉ C2ChartBall.OB e p r) :
    ∃ (t' : ι → ℝ) (z : X), z ∈ C2ChartBall.SB e p r ∧
      Tendsto (fun i => c i (t' i)) 𝒰 (𝓝 z) ∧
      (∀ᶠ i in 𝒰, a i ≤ t' i ∧ t' i < t i ∧
        ∀ u ∈ Icc (t' i) (t i), c i u ∈ C2ChartBall.CB e p r) ∧
      S.CausIn (chartBallSet e (e p) ro) z y ∧ y ≠ z := by
  classical
  have hyOB : ∀ᶠ i in 𝒰, c i (t i) ∈ C2ChartBall.OB e p r :=
    hy ((C2ChartBall.isOpen_OB e p r).mem_nhds hyO)
  have hentry : ∀ i, ∃ t' : ℝ,
      ((S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
        (∃ s ∈ Icc (a i) (t i), c i s ∉ C2ChartBall.OB e p r) ∧
          c i (t i) ∈ C2ChartBall.OB e p r) →
      a i ≤ t' ∧ t' < t i ∧ c i t' ∈ C2ChartBall.SB e p r ∧
        ∀ u ∈ Icc t' (t i), c i u ∈ C2ChartBall.CB e p r := by
    intro i
    by_cases h :
        (S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
        (∃ s ∈ Icc (a i) (t i), c i s ∉ C2ChartBall.OB e p r) ∧
          c i (t i) ∈ C2ChartBall.OB e p r
    · obtain ⟨⟨hci, _, htbi⟩, ⟨s, hs, hsO⟩, hO⟩ := h
      have hcont : ContinuousOn (c i) (Icc s (t i)) :=
        hci.continuousOn.mono (Icc_subset_Icc hs.1 htbi)
      obtain ⟨t', ht', hS, hC⟩ :=
        C2ChartBall.last_entry hcmp hr hs.2 hcont hsO hO
      exact ⟨t', fun _ => ⟨hs.1.trans ht'.1, ht'.2, hS, hC⟩⟩
    · exact ⟨t i, fun h' => absurd h' h⟩
  choose t' ht' using hentry
  have hev : ∀ᶠ i in 𝒰, a i ≤ t' i ∧ t' i < t i ∧
      c i (t' i) ∈ C2ChartBall.SB e p r ∧
      ∀ u ∈ Icc (t' i) (t i), c i u ∈ C2ChartBall.CB e p r := by
    filter_upwards [hc, hex, hyOB] with i h1 h2 h3 using ht' i ⟨h1, h2, h3⟩
  obtain ⟨z, hzS, hz⟩ := past_exists_tendsto_in_compact 𝒰
    (C2ChartBall.isCompact_SB hcmp hr) (hev.mono fun _ h => h.2.2.1)
  have hsegments : ∀ᶠ i in 𝒰,
      S.IsPWFutureCausalC2 (c i) (t' i) (t i) ∧
        ∀ u ∈ Icc (t' i) (t i), c i u ∈ C2ChartBall.CB e p r := by
    filter_upwards [hc, hev] with i hci hevi
    exact ⟨hci.1.restrict hevi.1 hevi.2.1 hci.2.2, hevi.2.2.2⟩
  have hrel := local_causIn_of_segment_tendsto hcmp
    (C2ChartBall.isCompact_CB hcmp hr).isClosed
    (C2ChartBall.CB_sub_inner hcmp hr) hz hy hsegments
  refine ⟨t', z, hzS, hz,
    hev.mono (fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩), hrel.2.2, ?_⟩
  intro heq
  exact C2ChartBall.not_mem_OB_of_SB hcmp hr hzS (heq ▸ hyO)

/-- Incoming quasi-limit alternatives for original future causal segments.
The infinite alternative runs backwards through marked parameters, but its
actual causal connections retain their original future orientation. -/
private theorem __p2m_sourceProof_4219e5ae325cebe3 {ι : Type*} (𝒰 : Ultrafilter ι)
    (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i)) {z : X}
    (hz : Tendsto (fun i => c i (b i)) 𝒰 (𝓝 z)) :
    (∃ x, Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x) ∧ S.C2Caus x z) ∨
    ∃ (y : ℕ → X) (t : ℕ → ι → ℝ) (q : ℕ → X)
      (L : ∀ j, S.C2LocalChart (q j)) (r : ℕ → ℝ),
      y 0 = z ∧ t 0 = b ∧ (∀ j, 0 < r j ∧ r j < (L j).ri) ∧
      (∀ j, Tendsto (fun i => c i (t j i)) 𝒰 (𝓝 (y j))) ∧
      (∀ j, ∀ᶠ i in 𝒰, a i ≤ t (j + 1) i ∧ t (j + 1) i < t j i ∧
        t j i ≤ b i ∧
        ∀ s ∈ Icc (t (j + 1) i) (t j i), c i s ∈ (L j).CB (r j)) ∧
      (∀ j, y j ∈ (L j).CB (r j) ∧ y (j + 1) ∈ (L j).SB (r j) ∧
        S.CausIn (chartBallSet (L j).e ((L j).e (q j)) (L j).ro)
          (y (j + 1)) (y j) ∧ y j ≠ y (j + 1)) ∧
      (∀ j, S.C2Caus (y j) z) ∧ ¬ ∃ p, Tendsto y atTop (𝓝 p) := by
  classical
  obtain ⟨q₀, L₀, r₀, hL, hW⟩ := S.exists_uniform_charts
  let Inv : X × (ι → ℝ) → Prop := fun st =>
    Tendsto (fun i => c i (st.2 i)) 𝒰 (𝓝 st.1) ∧
    (∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      a i ≤ st.2 i ∧ st.2 i ≤ b i) ∧ S.C2Caus st.1 z
  let Stay : X × (ι → ℝ) → Prop := fun st =>
    ∀ᶠ i in 𝒰, ∀ s ∈ Icc (a i) (st.2 i), c i s ∈ (L₀ st.1).OB (r₀ st.1)
  let Step : X × (ι → ℝ) → X × (ι → ℝ) → Prop := fun st st' =>
    st'.1 ∈ (L₀ st.1).SB (r₀ st.1) ∧
    st.1 ∈ (L₀ st.1).CB (r₀ st.1) ∧
    S.CausIn (chartBallSet (L₀ st.1).e ((L₀ st.1).e (q₀ st.1)) (L₀ st.1).ro)
      st'.1 st.1 ∧ st.1 ≠ st'.1 ∧
    ∀ᶠ i in 𝒰, a i ≤ st'.2 i ∧ st'.2 i < st.2 i ∧
      ∀ s ∈ Icc (st'.2 i) (st.2 i), c i s ∈ (L₀ st.1).CB (r₀ st.1)
  have hfinal : ∀ st, Inv st → Stay st →
      ∃ x, Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x) ∧ S.C2Caus x z := by
    rintro ⟨y, t⟩ ⟨hy, hb, hyz⟩ hst
    simp only at hy hb hyz hst
    have hr := (hL y).2.1
    have hev : ∀ᶠ i in 𝒰,
        c i (a i) ∈ (L₀ y).CB (r₀ y) ∧ c i (t i) ∈ (L₀ y).CB (r₀ y) ∧
        S.CausIn (chartBallSet (L₀ y).e ((L₀ y).e (q₀ y)) (L₀ y).ro)
          (c i (a i)) (c i (t i)) := by
      filter_upwards [hb, hst] with i hbi hsi
      obtain ⟨hci, hati, htbi⟩ := hbi
      have haC : c i (a i) ∈ (L₀ y).CB (r₀ y) :=
        C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y)
          (hsi _ ⟨le_rfl, hati⟩)
      have htC : c i (t i) ∈ (L₀ y).CB (r₀ y) :=
        C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y)
          (hsi _ ⟨hati, le_rfl⟩)
      refine ⟨haC, htC, ?_⟩
      rcases eq_or_lt_of_le hati with heq | hlt
      · exact Or.inl (congrArg (c i) heq)
      · refine Or.inr ⟨c i, a i, t i, hci.restrict le_rfl hlt htbi,
          rfl, rfl, fun s hs => ?_⟩
        exact C2ChartBall.CB_sub_outer (L₀ y).hcmp hr
          (C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y) (hsi s hs))
    obtain ⟨x, _, hx⟩ := past_exists_tendsto_in_compact 𝒰
      (C2ChartBall.isCompact_CB (L₀ y).hcmp hr) (hev.mono fun _ h => h.1)
    have hrel := local_causIn_of_tendsto (L₀ y).hcmp
      (C2ChartBall.isCompact_CB (L₀ y).hcmp hr).isClosed
      (C2ChartBall.CB_sub_inner (L₀ y).hcmp hr) hx hy hev
    exact ⟨x, hx, (past_c2Caus_of_causIn hrel.2.2).trans hyz⟩
  have hstep : ∀ st, Inv st → ¬ Stay st → ∃ st', Step st st' ∧ Inv st' := by
    rintro ⟨y, t⟩ ⟨hy, hb, hyz⟩ hst
    simp only at hy hb hyz hst
    have hr := (hL y).2.1
    have hex : ∀ᶠ i in 𝒰,
        ∃ s ∈ Icc (a i) (t i), c i s ∉ (L₀ y).OB (r₀ y) := by
      have hnot := (𝒰.mem_or_compl_mem
        {i | ∀ s ∈ Icc (a i) (t i), c i s ∈ (L₀ y).OB (r₀ y)}).resolve_left hst
      filter_upwards [hnot] with i hi
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hi
      obtain ⟨s, hs, hsn⟩ := hi
      exact ⟨s, hs, hsn⟩
    obtain ⟨t', y', hy'S, hy', hev, hyrel, hne⟩ :=
      past_exists_entry_limit (L₀ y).hcmp hr 𝒰 hb hy (hL y).2.2 hex
    have hyC : y ∈ (L₀ y).CB (r₀ y) :=
      C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y) (hL y).2.2
    refine ⟨(y', t'), ⟨hy'S, hyC, hyrel, hne, hev⟩, hy', ?_, ?_⟩
    · filter_upwards [hb, hev] with i hbi hevi
      exact ⟨hbi.1, hevi.1, hevi.2.1.le.trans hbi.2.2⟩
    · exact (past_c2Caus_of_causIn hyrel).trans hyz
  by_cases hfin : ∃ st, Inv st ∧ Stay st
  · obtain ⟨st, h1, h2⟩ := hfin
    exact Or.inl (hfinal st h1 h2)
  push Not at hfin
  right
  have hnext : ∀ st, ∃ st', Inv st → Step st st' ∧ Inv st' := fun st => by
    by_cases h : Inv st
    · obtain ⟨st', h'⟩ := hstep st h (hfin st h)
      exact ⟨st', fun _ => h'⟩
    · exact ⟨st, fun h' => absurd h' h⟩
  choose N hN using hnext
  let sq : ℕ → X × (ι → ℝ) := fun j =>
    Nat.rec (motive := fun _ => X × (ι → ℝ)) (z, b) (fun _ st => N st) j
  have hinv : ∀ j, Inv (sq j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hz, ?_, Or.inl rfl⟩
      filter_upwards [hc] with i hi
      exact ⟨hi, (hi.lt (fun _ _ _ hσ => hσ.1)).le, le_rfl⟩
    | succ j ih => exact (hN (sq j) ih).2
  have hS : ∀ j, Step (sq j) (sq (j + 1)) := fun j => (hN (sq j) (hinv j)).1
  refine ⟨fun j => (sq j).1, fun j => (sq j).2,
    fun j => q₀ (sq j).1, fun j => L₀ (sq j).1, fun j => r₀ (sq j).1,
    rfl, rfl, fun j => ⟨(hL _).1, (hL _).2.1⟩,
    fun j => (hinv j).1, fun j => ?_, fun j => ?_,
    fun j => (hinv j).2.2, ?_⟩
  · filter_upwards [(hinv j).2.1, (hS j).2.2.2.2] with i h1 h2
    exact ⟨h2.1, h2.2.1, h1.2.2, h2.2.2⟩
  · exact ⟨(hS j).2.1, (hS j).1, (hS j).2.2.1, (hS j).2.2.2.1⟩
  · rintro ⟨p, hp⟩
    obtain ⟨W, hW', hWsub⟩ := hW p
    have h1 : ∀ᶠ j in atTop, (sq j).1 ∈ W := hp hW'
    have h2 : ∀ᶠ j in atTop, (sq (j + 1)).1 ∈ W :=
      (tendsto_add_atTop_iff_nat 1).2 hp hW'
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact (L₀ (sq j).1).not_mem_OB_of_SB (hL _).2.1 (hS j).1
      (hWsub _ hj1 hj2)

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_4219e5ae325cebe3) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_4219e5ae325cebe3
