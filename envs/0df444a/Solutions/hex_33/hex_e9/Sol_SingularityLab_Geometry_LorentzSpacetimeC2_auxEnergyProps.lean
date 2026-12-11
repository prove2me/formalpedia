-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:24:40.344698+00:00
-- url     : https://prove2.me/submissions/827bf299-8b9c-437d-b395-bcc22fca40e5

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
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
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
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
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_92.hex_c1.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_continuousAt
import Theorems.hex_58.hex_df.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_readings
import Theorems.hex_3d.hex_58.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_continuousAt_gA_family
import Theorems.hex_1b.hex_3e.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_continuousAt_rep_riem_family
import Theorems.hex_26.hex_75.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energy_hasDerivAt
import Theorems.hex_4e.hex_8f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energy_zero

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
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



























private theorem rep_add (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) :
    rep e γ (V + W) t = rep e γ V t + rep e γ W t := by
  simp [rep]

private theorem rep_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (c : ℝ) (V : ℝ → E) (t : ℝ) :
    rep e γ (c • V) t = c • rep e γ V t := by
  simp [rep]























namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)







































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)































private theorem rep_add_fun (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) :
    rep e γ (V + W) = rep e γ V + rep e γ W := funext fun s => rep_add e γ V W s

private theorem rep_smul_fun (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (c : ℝ) (V : ℝ → E) :
    rep e γ (c • V) = c • rep e γ V := funext fun s => rep_smul e γ c V s





private theorem covDA_add {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hV : AlongDiffAt γ V t)
    (hW : AlongDiffAt γ W t) : S.covDA γ (V + W) t = S.covDA γ V t + S.covDA γ W t := by
  simp only [covDA, LorentzMetricC2.covD, rep_add_fun, Pi.add_apply, deriv_add hV hW, map_add]
  abel

private theorem covDA_smul {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (c : ℝ) (hV : AlongDiffAt γ V t) :
    S.covDA γ (c • V) t = c • S.covDA γ V t := by
  simp only [covDA, LorentzMetricC2.covD, rep_smul_fun, Pi.smul_apply, deriv_const_smul c hV,
    map_smul, smul_add]











































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_fsmul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (f : ℝ → ℝ) (V : ℝ → E) :
    rep e γ (fun t => f t • V t) = fun t => f t • rep e γ V t :=
  funext fun s => by simp only [rep, map_smul]

private theorem rep_add_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (ε : ℝ) :
    rep e γ (fun t => V t + ε • W t) = fun t => rep e γ V t + ε • rep e γ W t :=
  funext fun s => by simp only [rep, map_add, map_smul]

private theorem c1Along_fsmul {γ : ℝ → X} {I : Set ℝ} {f : ℝ → ℝ} {V : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hV : C1Along γ V I) : C1Along γ (fun t => f t • V t) I := fun t ht => by
  rw [rep_fsmul]
  exact hf.contDiffAt.smul (hV t ht)

private theorem c1Along_add_smul {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : C1Along γ V I)
    (hW : C1Along γ W I) (ε : ℝ) : C1Along γ (fun t => V t + ε • W t) I := fun t ht => by
  rw [rep_add_smul]
  exact (hV t ht).add ((hW t ht).const_smul ε)

private theorem c1Along_smul {γ : ℝ → X} {I : Set ℝ} {W : ℝ → E} (hW : C1Along γ W I) (ε : ℝ) :
    C1Along γ (fun t => ε • W t) I := c1Along_fsmul contDiff_const hW

private theorem C1Along.alongDiffAt {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} (hV : C1Along γ V I) {t : ℝ}
    (ht : t ∈ I) : AlongDiffAt γ V t :=
  (hV t ht).differentiableAt (by norm_num)



namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}



















end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Generic

variable {Q : Type*} [TopologicalSpace Q]





end Generic

section Aux

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E}





private theorem c1Along_auxField (hV : C1Along γ V I) (hZ : C1Along γ Z I) (u : ℝ) :
    C1Along γ (auxField V Z u) I :=
  c1Along_add_smul hV hZ u






end Aux

end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Box3

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E} {η L R : ℝ}









/-- §3 the actual `r`-derivatives of the auxiliary energy, `r = 0` values, joint continuity. -/
private theorem __p2m_sourceProof_8a9afcf612605d5f (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hη : 0 < η) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R) :
    SG25Spec.AuxEnergyProps S γ V Z η L R := by
  have hIoo : Ioo L R ⊆ I := fun t ht => hLR (Ioo_subset_Icc_self ht)
  refine ⟨fun u hu t ht r hr => ?_, fun u hu t ht => ?_, fun t ht => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := S.energy_hasDerivAt hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu) hr ht
    exact ⟨h1, h2.const_mul 2⟩
  · obtain ⟨h1, h2, h3⟩ := S.energy_zero hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu) ht
    refine ⟨h1, ?_, by rw [h3]⟩
    rw [h2]
    have hVd := hV.alongDiffAt (hIoo ht)
    have hZd := hZ.alongDiffAt (hIoo ht)
    have hZd' : AlongDiffAt γ (u • Z) t := (c1Along_smul hZ u).alongDiffAt (hIoo ht)
    have hcov : S.covDA γ (auxField V Z u) t = S.covDA γ V t + u • S.covDA γ Z t := by
      show S.covDA γ (V + u • Z) t = _
      rw [S.covDA_add hVd hZd', S.covDA_smul u hZd]
    simp only [gA, hcov, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  · have h3 := (S.energy_zero hγ (c1Along_auxField hV hZ 0) hη hLR
      (hbox 0 ⟨by linarith, hη⟩) ht).2.2
    have hV0 : auxField V Z 0 = V := funext fun r => by simp [auxField]
    rw [h3, hV0]
  · obtain ⟨hU, -, -⟩ := S.aux_readings hγ hV hZ hη hLR hbox
      (chart_mem_atlas E (S.auxVar γ V Z p.1 p.2.1 p.2.2)) hp (mem_chart_source E _)
    exact (S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (B := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) (S.aux_continuousAt hγ hV hZ hLR hbox hp) (mem_chart_source E _)
      hU hU).continuousWithinAt
  · obtain ⟨hU, hP, -⟩ := S.aux_readings hγ hV hZ hη hLR hbox
      (chart_mem_atlas E (S.auxVar γ V Z p.1 p.2.1 p.2.2)) hp (mem_chart_source E _)
    exact (continuousAt_const.mul (S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.radialP γ (auxField V Z q.2.1) q.2.2)
      (B := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) (S.aux_continuousAt hγ hV hZ hLR hbox hp) (mem_chart_source E _)
      hP hU)).continuousWithinAt
  · obtain ⟨hU, hP, hW⟩ := S.aux_readings hγ hV hZ hη hLR hbox
      (chart_mem_atlas E (S.auxVar γ V Z p.1 p.2.1 p.2.2)) hp (mem_chart_source E _)
    have hx := S.aux_continuousAt hγ hV hZ hLR hbox hp
    have h1 := S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.radialP γ (auxField V Z q.2.1) q.2.2)
      (B := fun q => S.radialP γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) hx (mem_chart_source E _) hP hP
    have hRr := S.continuousAt_rep_riem_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (U := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (W := fun q => S.radialW γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) hx (mem_chart_source E _) hU hW
    have h2 := S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.riemA (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
        (S.radialU γ (auxField V Z q.2.1) q.2.2) (S.radialW γ (auxField V Z q.2.1) q.2.2)
        (S.radialW γ (auxField V Z q.2.1) q.2.2))
      (B := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) hx (mem_chart_source E _) hRr hU
    exact (continuousAt_const.mul (h1.sub h2)).continuousWithinAt



end Box3



end LorentzSpacetimeC2

end SingularityLab.Geometry


end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_8a9afcf612605d5f) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_8a9afcf612605d5f
