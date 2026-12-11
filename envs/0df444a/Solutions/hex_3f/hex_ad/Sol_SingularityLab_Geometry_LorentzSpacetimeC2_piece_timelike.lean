-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:30:56.990262+00:00
-- url     : https://prove2.me/submissions/4d756b41-b52b-4eee-ba09-c858982aff2a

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
import Theorems.hex_33.hex_e9.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_auxEnergyProps
import Theorems.hex_92.hex_c1.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_continuousAt
import Theorems.hex_be.hex_8e.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_read
import Theorems.hex_58.hex_df.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_readings
import Theorems.hex_0d.hex_23.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_uniform
import Theorems.hex_c4.hex_dd.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_corrEnergyUniform
import Theorems.hex_2c.hex_45.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_corrFamilyProps
import Theorems.hex_e5.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps
import Theorems.hex_67.hex_f7.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialP_zero
import Theorems.hex_96.hex_b2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_readings_continuousAt
import Theorems.hex_59.hex_15.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_variation_at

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

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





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

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1





variable (S)





/-- **§3 items 4–5** on a common `LocRep` box. -/
private theorem radialJacobiProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialJacobiProps S γ V η L R := by
  refine ⟨fun t ht s hs => ?_, fun t ht => ⟨?_, S.radialP_zero hγ hV hLR hbox hη ht⟩,
    fun e' he' s hs t ht hsrc => (S.radial_variation_at hγ hV hLR hbox hs ht he' hsrc).2,
    fun e' he' p hp hsrc => S.radial_readings_continuousAt hγ hV hη hLR hbox he' hp hsrc⟩
  · exact (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
      (mem_chart_source E _)).1
  · show vel (S.radialSlice γ V 0) t = vel γ t
    rw [radialSlice_zero]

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



private theorem rep_add_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (ε : ℝ) :
    rep e γ (fun t => V t + ε • W t) = fun t => rep e γ V t + ε • rep e γ W t :=
  funext fun s => by simp only [rep, map_add, map_smul]



private theorem c1Along_add_smul {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : C1Along γ V I)
    (hW : C1Along γ W I) (ε : ℝ) : C1Along γ (fun t => V t + ε • W t) I := fun t ht => by
  rw [rep_add_smul]
  exact (hV t ht).add ((hW t ht).const_smul ε)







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







/-- §3 the auxiliary family block on the common box. -/
private theorem auxFamilyProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hη : 0 < η) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R) :
    SG25Spec.AuxFamilyProps S γ V Z η L R :=
  ⟨fun u hu => ⟨S.radialFamilyProps hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu),
    S.radialJacobiProps hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu)⟩,
    fun _ hp => (S.aux_continuousAt hγ hV hZ hLR hbox hp).continuousWithinAt,

    fun _ he' _ hp hsrc => ⟨S.aux_read hγ hV hZ hLR hbox he' hp hsrc,
      S.aux_readings hγ hV hZ hη hLR hbox he' hp hsrc⟩⟩





end Box3

/-- **§3 common domain and regularity** (`CorrCommonFamily`). -/
private theorem corrCommonFamily : SG25Spec.CorrCommonFamily (E := E) (X := X) := by
  intro S γ I V Z a b hγ hab habI hV hZ
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.aux_uniform hγ hV hZ hab habI
  exact ⟨η, L, R, hη, hLa, hbR, hLR, S.auxFamilyProps hγ hV hZ hη hLR hbox,
    S.auxEnergyProps hγ hV hZ hη hLR hbox, S.corrFamilyProps hγ hV hZ hη hLR hbox⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry


end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Prim

variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}



















end Prim

section Piece

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E}

/-- One corrected piece with `Q ≡ c < 0`: negative energy `≤ (c/2) s²` and actual `C¹` future
timelike slices for all small `s ≠ 0` (future direction from the time-field chart dictionary,
continuity and compactness). -/
private theorem __p2m_sourceProof_02d50d2369073c69 (hγ : S.IsSpacetimeGeodesic γ I) {α β c : ℝ} (hαβ : α ≤ β)
    (hI : Icc α β ⊆ I) (hV : C1Along γ V I) (hZ : C1Along γ Z I)
    (hnull : ∀ t ∈ Icc α β, S.gA γ (vel γ) (vel γ) t = 0)
    (hne : ∀ t ∈ Icc α β, vel (E := E) γ t ≠ 0)
    (hfut : ∀ t ∈ Icc α β, S.IsFutureVecC2 (γ t) (vel γ t))
    (hDV : ∀ t ∈ Icc α β, S.gA γ (S.covDA γ V) (vel γ) t = 0)
    (hQ : ∀ t ∈ Icc α β, S.corrDensity γ V Z t = c) (hc : c < 0) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < δ →
      (∀ t ∈ Icc α β, S.corrEnergy γ V Z s t ≤ c / 2 * s ^ 2) ∧
      S.IsFutureTimelikeC1On (S.corrSlice γ V Z s) α β := by
  obtain ⟨δ₁, hδ₁, hest⟩ := corrEnergyUniform S γ I V Z α β hγ hαβ hI hV hZ hnull hDV (-c / 2)
    (by linarith)
  obtain ⟨η, L, R, hη, hLα, hβR, -, -, -, hC⟩ := corrCommonFamily S γ I V Z α β hγ hαβ hI hV hZ
  have hsub : Icc α β ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbo : IsOpen (Ioo (-η) η ×ˢ Ioo L R) := isOpen_Ioo.prod isOpen_Ioo
  have hsl0 : S.corrSlice γ V Z 0 = γ := funext fun t => (S.maxGeo_spec (γ t) _ 0).2.1
  have hfutT : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc α β, ∃ (e : OpenPartialHomeomorph X E)
      (he : e ∈ atlas E X), S.corrVar γ V Z s t ∈ e.source ∧
      (S.metric e he).g (e (S.corrVar γ V Z s t)) (S.timeField e he (e (S.corrVar γ V Z s t)))
        (rep e (S.corrSlice γ V Z s) (vel (S.corrSlice γ V Z s)) t) < 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₁ ht₁ => ?_
    have he : chartAt E (γ t₁) ∈ atlas E X := chart_mem_atlas E (γ t₁)
    have hp : ((0 : ℝ), t₁) ∈ Ioo (-η) η ×ˢ Ioo L R := ⟨⟨by linarith, hη⟩, hsub ht₁⟩
    have h0 : S.corrVar γ V Z 0 t₁ = γ t₁ := hC.2.1 t₁ (hsub ht₁)
    have hsrc : S.corrVar γ V Z 0 t₁ ∈ (chartAt E (γ t₁)).source := by
      rw [h0]; exact mem_chart_source E _
    obtain ⟨hpos, hvel⟩ := hC.2.2.2.1 _ he _ hp hsrc
    have hposc := hpos.continuousAt
    have hxc : ContinuousAt (fun q : ℝ × ℝ => S.corrVar γ V Z q.1 q.2) ((0 : ℝ), t₁) :=
      (hC.2.2.1 _ hp).continuousAt (hbo.mem_nhds hp)
    have hmem : (chartAt E (γ t₁)) (S.corrVar γ V Z 0 t₁) ∈ (S.metric _ he).U :=
      S.metric_mem_U he hsrc
    have hgc : ContinuousAt (fun q : ℝ × ℝ =>
        (S.metric _ he).g ((chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))) ((0 : ℝ), t₁) :=
      ContinuousAt.comp (g := (S.metric _ he).g)
        (f := fun q : ℝ × ℝ => (chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))
        ((S.metric _ he).contDiffAt_g hmem).continuousAt hposc
    have hTc : ContinuousAt (fun q : ℝ × ℝ =>
        S.timeField _ he ((chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))) ((0 : ℝ), t₁) :=
      ContinuousAt.comp (g := S.timeField _ he)
        (f := fun q : ℝ × ℝ => (chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))
        ((S.timeField_cont _ he).continuousAt
          ((chartAt E (γ t₁)).open_target.mem_nhds ((chartAt E (γ t₁)).map_source hsrc)))
        hposc
    have hFc := (hgc.clm_apply hTc).clm_apply hvel
    have hval : (S.metric _ he).g ((chartAt E (γ t₁)) (S.corrVar γ V Z 0 t₁))
        (S.timeField _ he ((chartAt E (γ t₁)) (S.corrVar γ V Z 0 t₁)))
        (rep (chartAt E (γ t₁)) (S.corrSlice γ V Z 0) (vel (S.corrSlice γ V Z 0)) t₁) < 0 := by
      rw [hsl0, h0]
      exact (S.isFutureVecC2_iff_chart (le_of_eq (hnull t₁ ht₁)) (hne t₁ ht₁) he
        (mem_chart_source E _)).1 (hfut t₁ ht₁)
    have hev := hFc.preimage_mem_nhds (Iio_mem_nhds hval)
    have hev2 := hxc.preimage_mem_nhds ((chartAt E (γ t₁)).open_source.mem_nhds hsrc)
    filter_upwards [hev, hev2] with q hq1 hq2
    exact ⟨_, he, hq2, hq1⟩
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hfutT
  refine ⟨min (min δ₁ δ₂) η, lt_min (lt_min hδ₁ hδ₂) hη, fun s hs0 hs => ?_⟩
  have hs1 : |s| < δ₁ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : |s| < δ₂ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
  have hsη : s ∈ Ioo (-η) η := abs_lt.1 (lt_of_lt_of_le hs (min_le_right _ _))
  have hsq : 0 < s ^ 2 := sq_pos_iff.2 hs0
  have hE : ∀ t ∈ Icc α β, S.corrEnergy γ V Z s t ≤ c / 2 * s ^ 2 := fun t ht => by
    have h := (abs_le.1 (hest s hs1 t ht)).2
    rw [hQ t ht] at h
    calc S.corrEnergy γ V Z s t ≤ s ^ 2 * c + -c / 2 * s ^ 2 := by linarith
      _ = c / 2 * s ^ 2 := by ring
  refine ⟨hE, fun t ht => ?_⟩
  obtain ⟨hcont, hcd⟩ := hC.2.2.2.2 s hsη t (hsub ht)
  have hneg : S.corrEnergy γ V Z s t < 0 :=
    lt_of_le_of_lt (hE t ht) (mul_neg_of_neg_of_pos (by linarith) hsq)
  refine ⟨hcont, hcd, hneg, ?_⟩
  obtain ⟨e, he, hsrc, hF⟩ := hball (by rw [Real.dist_eq, sub_zero]; exact hs2) t ht
  have hlt : (S.met (S.corrSlice γ V Z s t)).g (chartAt E (S.corrSlice γ V Z s t)
      (S.corrSlice γ V Z s t)) (vel (S.corrSlice γ V Z s) t) (vel (S.corrSlice γ V Z s) t) < 0 :=
    hneg
  have hv0 : vel (E := E) (S.corrSlice γ V Z s) t ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hlt

    exact lt_irrefl 0 hlt
  exact (S.isFutureVecC2_iff_chart hlt.le hv0 he hsrc).2 hF

end Piece





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_02d50d2369073c69) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_02d50d2369073c69
