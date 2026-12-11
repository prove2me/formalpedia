-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.corner_saturation
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:31:08.602794+00:00
-- url     : https://prove2.me/submissions/27a19ef2-2237-4d75-ab3e-0f9276f3999f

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
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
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
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_91.hex_72.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_eq_end_parallel
import Theorems.hex_d8.hex_59.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_eq_start_parallel
import Theorems.hex_85.hex_11.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_chart_cone
import Theorems.hex_82.hex_c8.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_spliceProps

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
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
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
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace SG27Cone

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT











end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}





















private theorem coneC0_zero (y : E) : S.coneC0 e he y 0 := by simp [coneC0]











end LorentzSpacetimeC2



private theorem contDiffAt_chart_of_pref {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    ContDiffAt ℝ 1 (fun s => e (σ s)) t := by
  set c := chartAt E (σ t)
  have hτ : ContDiffAt ℝ 1 (transition c e) (c (σ t)) :=
    (transition_contDiffAt (chart_mem_atlas E (σ t)) he
      (mem_transition_source (mem_chart_source E (σ t)) ht)).of_le (by norm_num)
  exact (hτ.comp t h).congr_of_eventuallyEq (chart_curve_eventuallyEq hc (mem_chart_source E _))



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}





private theorem log_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : E} (hx : x ∈ Metric.ball x₀ r) :
    Φ x x = 0 :=
  hL.2.2.2.2.2.1 x hx





































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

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





end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}



















































variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}

private theorem logVec_apply (x y : X) : logVec e Φ x y = Φ (e x) (e y) := rfl





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}



























private theorem logRho_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : X} (hx : x ∈ chartBallSet e x₀ r) :
    S.logRho e he Φ x x = 0 := by
  simp only [logRho, logQ, logVec_apply, log_self hL hx.2, map_zero, neg_zero, Real.sqrt_zero]















end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG27Spec SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The splice reads the left piece on `t ≤ m`. -/
private theorem splice_of_le {σ₀ σ₁ : ℝ → X} {m t : ℝ} (ht : t ≤ m) :
    splice σ₀ σ₁ m t = σ₀ t := if_pos ht

/-- The splice reads the right piece on `m < t`. -/
private theorem splice_of_gt {σ₀ σ₁ : ℝ → X} {m t : ℝ} (ht : m < t) :
    splice σ₀ σ₁ m t = σ₁ t := if_neg (not_le.2 ht)





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E} {p : X} {ro ri : ℝ}


/-- The actual proper time of a `C¹` piece is the chart integral of `√(-g(η′,η′))`. -/
private theorem properTime_chartSpeed {σ : ℝ → X} {a b : ℝ} (hc : S.CCPiece σ a b)
    (hae : e ∈ atlas E X) (hsrc : ∀ t ∈ Icc a b, σ t ∈ e.source) :
    S.properTimeC2 σ a b = ∫ t in a..b, S.chartSpeedC2 e he (fun s => e (σ s)) t := by
  unfold properTimeC2
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hc.1.le] at ht
  obtain ⟨hcont, hcd, hv0, hgA, hF⟩ := hc.2 t ht
  have hcone := piece_chart_cone (e := e) hae (hsrc t ht) hcont hcd hv0 hgA hF
  simp only [chartSpeedC2]
  rw [hcone.2.2]

/-- **Saturation**: attainment of the radial bound by a spliced two-piece curve forces the two
actual join velocities to be positively proportional. -/
private theorem __p2m_sourceProof_f53417ab9c13860b (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀)
    (hPWC : PWCausalCompareProps S e he x₀ r Φ)
    {σ₀ σ₁ : ℝ → X} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hσ₀ : S.CCPiece σ₀ a m) (hσ₁ : S.CCPiece σ₁ m b) (hjoin : σ₀ m = σ₁ m)
    (hR₀ : ∀ t ∈ Icc a m, σ₀ t ∈ chartBallSet e x₀ r)
    (hR₁ : ∀ t ∈ Icc m b, σ₁ t ∈ chartBallSet e x₀ r)
    (hxz : σ₀ a ≠ σ₀ m)
    (heq : S.properTimeC2 (splice σ₀ σ₁ m) a b = S.logRho e he Φ (σ₀ a) (σ₁ b)) :
    ∃ c : ℝ, 0 < c ∧ vel (E := E) σ₁ m = c • vel (E := E) σ₀ m := by
  obtain ⟨-, -, hPWsplice, hend0, hend1, htimeS⟩ :=
    spliceProps S σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin
  have hxR : σ₀ a ∈ chartBallSet e x₀ r := hR₀ a ⟨le_rfl, ham.le⟩
  have hlog_x : S.coneC0 e he (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ a))) := by
    rw [show Φ (e (σ₀ a)) (e (σ₀ a)) = 0 from log_self hL hxR.2]
    exact coneC0_zero _
  have hRsplice : ∀ t ∈ Icc a b, splice σ₀ σ₁ m t ∈ chartBallSet e x₀ r := by
    intro t ht
    by_cases htm : t ≤ m
    · rw [splice_of_le htm]; exact hR₀ t ⟨ht.1, htm⟩
    · rw [splice_of_gt (not_le.1 htm)]; exact hR₁ t ⟨(not_le.1 htm).le, ht.2⟩
  have hlog_x' : S.logRel0 e he Φ (σ₀ a) (splice σ₀ σ₁ m a) := by
    rw [hend0]; exact hlog_x
  have hrel0S : ∀ t ∈ Icc a b, S.logRel0 e he Φ (σ₀ a) (splice σ₀ σ₁ m t) :=
    (hPWC (σ₀ a) hxR (splice σ₀ σ₁ m) a b hPWsplice hRsplice hlog_x').1

  have hlen0 : S.properTimeC2 σ₀ a m ≤ S.logRho e he Φ (σ₀ a) (σ₀ m) := by
    have hpw0 : S.IsPWFutureCausalC2 σ₀ a m := PWC2.piece σ₀ hσ₀ (fun _ _ => rfl)
    have := (hPWC (σ₀ a) hxR σ₀ a m hpw0 (fun t ht => hR₀ t ht) hlog_x).2.2.1
    rwa [logRho_self hL hxR, sub_zero] at this

  have hrel0z : S.logRel0 e he Φ (σ₀ a) (σ₁ m) := by
    have h := hrel0S m ⟨ham.le, hmb.le⟩
    rw [splice_of_le le_rfl, hjoin] at h
    exact h
  have hlen1 : S.properTimeC2 σ₁ m b ≤
      S.logRho e he Φ (σ₀ a) (σ₁ b) - S.logRho e he Φ (σ₀ a) (σ₀ m) := by
    have hpw1 : S.IsPWFutureCausalC2 σ₁ m b := PWC2.piece σ₁ hσ₁ (fun _ _ => rfl)
    have := (hPWC (σ₀ a) hxR σ₁ m b hpw1 (fun t ht => hR₁ t ht) hrel0z).2.2.1
    rw [← hjoin] at this
    exact this

  have hL0 : S.properTimeC2 σ₀ a m = S.logRho e he Φ (σ₀ a) (σ₀ m) := by
    linarith [heq, htimeS, hlen0, hlen1]
  have hL1 : S.properTimeC2 σ₁ m b =
      S.logRho e he Φ (σ₀ a) (σ₁ b) - S.logRho e he Φ (σ₀ a) (σ₀ m) := by

    linarith [heq, htimeS, hlen0, hlen1]
  have hsrc0 : ∀ t ∈ Icc a m, σ₀ t ∈ e.source := fun t ht => (hR₀ t ht).1
  have hsrc1 : ∀ t ∈ Icc m b, σ₁ t ∈ e.source := fun t ht => (hR₁ t ht).1
  have hQx : Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ a)))
      (Φ (e (σ₀ a)) (e (σ₀ a))))) = 0 := by
    have h := logRho_self (S := S) (e := e) (he := he) (Φ := Φ) hL hxR
    simpa [logRho, logQ, logVec] using h

  have heq0' : ∫ t in a..m, S.chartSpeedC2 e he (fun s => e (σ₀ s)) t =
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ m)))
        (Φ (e (σ₀ a)) (e (σ₀ m))))) -
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ a)))
        (Φ (e (σ₀ a)) (e (σ₀ a))))) := by
    rw [← properTime_chartSpeed hσ₀ he hsrc0, hL0]
    simp only [logRho, logQ, logVec]
    rw [hQx, sub_zero]
  have hη0 : ∀ t ∈ Icc a m, ContDiffAt ℝ 1 (fun s => e (σ₀ s)) t := fun t ht =>
    contDiffAt_chart_of_pref (hσ₀.2 t ht).1 (hσ₀.2 t ht).2.1 he (hR₀ t ht).1
  have hcone0 : ∀ t ∈ Icc a m, S.coneC0 e he (e (σ₀ t)) (deriv (fun s => e (σ₀ s)) t) :=
    fun t ht =>
      (piece_chart_cone (e := e) he (hR₀ t ht).1 (hσ₀.2 t ht).1 (hσ₀.2 t ht).2.1
        (hσ₀.2 t ht).2.2.1 (hσ₀.2 t ht).2.2.2.1 (hσ₀.2 t ht).2.2.2.2).1.2
  have hwb0 : Φ (e (σ₀ a)) (e (σ₀ m)) ≠ 0 := by
    intro h0
    have h1 := log_exp hL hxR.2 (hR₀ m ⟨ham.le, le_rfl⟩).2
    rw [show Φ (e (σ₀ a)) (e (σ₀ m)) = 0 from h0,
      expRead_zero hZ (ball_r_sub hL hxR.2)] at h1
    exact hxz (e.injOn hxR.1 (hR₀ m ⟨ham.le, le_rfl⟩).1 h1)
  have hcd0 : CurveDiffAt (E := E) σ₀ m :=
    ⟨(hσ₀.2 m ⟨ham.le, le_rfl⟩).1, (hσ₀.2 m ⟨ham.le, le_rfl⟩).2.1.differentiableAt (by norm_num)⟩
  have hv0m : deriv (fun s => e (σ₀ s)) m ≠ 0 := by
    have hrep := deriv_chart hcd0 he (hR₀ m ⟨ham.le, le_rfl⟩).1
    rw [hrep]
    exact fun h0 => (hσ₀.2 m ⟨ham.le, le_rfl⟩).2.2.1
      (trD_injective (chart_mem_atlas E (σ₀ m)) he (mem_chart_source E (σ₀ m))
        (hR₀ m ⟨ham.le, le_rfl⟩).1 (h0.trans (map_zero _).symm))
  obtain ⟨c₀, hc₀, heq₀⟩ := eq_end_parallel hD hκ hZ hL hR hG hT₀ hxR.2 ham hη0
    (fun t ht => (hR₀ t ht).2) hcone0 hlog_x heq0' hwb0 hv0m
  have hQy : ∫ t in m..b, S.chartSpeedC2 e he (fun s => e (σ₁ s)) t =
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₁ b)))
        (Φ (e (σ₀ a)) (e (σ₁ b))))) -
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₁ m)))
        (Φ (e (σ₀ a)) (e (σ₁ m))))) := by
    rw [← properTime_chartSpeed hσ₁ he hsrc1, hL1]
    simp only [logRho, logQ, logVec]
    rw [← hjoin]
  have hη1 : ∀ t ∈ Icc m b, ContDiffAt ℝ 1 (fun s => e (σ₁ s)) t := fun t ht =>

    contDiffAt_chart_of_pref (hσ₁.2 t ht).1 (hσ₁.2 t ht).2.1 he (hR₁ t ht).1
  have hcone1 : ∀ t ∈ Icc m b, S.coneC0 e he (e (σ₁ t)) (deriv (fun s => e (σ₁ s)) t) :=
    fun t ht =>
      (piece_chart_cone (e := e) he (hR₁ t ht).1 (hσ₁.2 t ht).1 (hσ₁.2 t ht).2.1
        (hσ₁.2 t ht).2.2.1 (hσ₁.2 t ht).2.2.2.1 (hσ₁.2 t ht).2.2.2.2).1.2
  have hwa1 : Φ (e (σ₀ a)) (e (σ₁ m)) ≠ 0 := by
    have h := hwb0
    rwa [hjoin] at h
  have hmb' : m ∈ Icc m b := ⟨le_rfl, hmb.le⟩
  have hcd1 : CurveDiffAt (E := E) σ₁ m :=
    ⟨(hσ₁.2 m hmb').1, (hσ₁.2 m hmb').2.1.differentiableAt (by norm_num)⟩
  have hv1m : deriv (fun s => e (σ₁ s)) m ≠ 0 := by

    have hrep := deriv_chart hcd1 he (hR₁ m hmb').1
    rw [hrep]
    exact fun h0 => (hσ₁.2 m hmb').2.2.1
      (trD_injective (chart_mem_atlas E (σ₁ m)) he (mem_chart_source E (σ₁ m))
        (hR₁ m hmb').1 (h0.trans (map_zero _).symm))

  obtain ⟨c₁, hc₁, heq₁⟩ := eq_start_parallel hD hκ hZ hL hR hG hT₀ hxR.2 hmb hη1
    (fun t ht => (hR₁ t ht).2) hcone1 hrel0z hQy hwa1 hv1m
  have hP'P : fderiv ℝ (S.expRead e (e (σ₀ a))) (Φ (e (σ₀ a)) (e (σ₁ m)))
        (Φ (e (σ₀ a)) (e (σ₁ m))) =
      fderiv ℝ (S.expRead e (e (σ₀ a))) (Φ (e (σ₀ a)) (e (σ₀ m)))
        (Φ (e (σ₀ a)) (e (σ₀ m))) := by
    rw [hjoin]

  have hvec : deriv (fun t => e (σ₁ t)) m = (c₁ / c₀) • deriv (fun t => e (σ₀ t)) m := by
    rw [heq₁, heq₀, hP'P, smul_smul, div_mul_cancel₀ c₁ hc₀.ne']


  have hk : 0 < c₁ / c₀ := div_pos hc₁ hc₀
  have hvel : vel (E := E) σ₁ m = (c₁ / c₀) • vel (E := E) σ₀ m := by
    have hrep1 : deriv (fun t => e (σ₁ t)) m =
        trD (chartAt E (σ₁ m)) e (σ₁ m) (vel (E := E) σ₁ m) :=
      deriv_chart (γ := σ₁) (t := m) hcd1 he (hR₁ m hmb').1

    have hrep0 : deriv (fun t => e (σ₀ t)) m =
        trD (chartAt E (σ₀ m)) e (σ₀ m) (vel (E := E) σ₀ m) :=
      deriv_chart (γ := σ₀) (t := m) hcd0 he (hR₀ m ⟨ham.le, le_rfl⟩).1
    rw [hrep1, hrep0] at hvec
    rw [← hjoin, ← map_smul] at hvec


    exact trD_injective (chart_mem_atlas E (σ₀ m)) he (mem_chart_source E (σ₀ m))
      (hR₀ m ⟨ham.le, le_rfl⟩).1 hvec
  exact ⟨c₁ / c₀, hk, hvel⟩






end LorentzSpacetimeC2

end SingularityLab.Geometry


end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f53417ab9c13860b) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f53417ab9c13860b
