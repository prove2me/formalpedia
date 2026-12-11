-- Prove2me | Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
-- name    : SingularityLab_C2ProofContext_Geometry_SG29Reparam
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:37:33.138901+00:00
-- url     : https://prove2.me/theorems/1e47b1b6-986a-5fd2-b5f0-3021fb5b7038
-- title:
--   Singularity Theorems II: SG29Reparam construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG29Reparam`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_affine'`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine'`, `SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine`, `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine`, `SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG29Reparam.lean, retained whole commands within lines 34–142. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG29Reparam.lean#L34-L142. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec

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
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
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




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzMetricC2

/-- §6 **affine reparametrisation of a `C²` chart geodesic** (translation composed with scaling;
the frozen `C²` files carry only the pure scaling `comp_mul`). -/
theorem IsGeodesic.comp_affine' {M : LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ}
    (h : M.IsGeodesic c K) {l : ℝ} (hl : l ≠ 0) (m : ℝ) :
    M.IsGeodesic (fun s => c (l * s + m)) ((fun s => l * s + m) ⁻¹' K) := by
  have hcont : Continuous fun s : ℝ => l * s + m := by fun_prop
  have hopen : IsOpen ((fun s => l * s + m) ⁻¹' K) := h.isOpen.preimage hcont
  have himg : (fun s => l * s + m) ⁻¹' K = (fun r => (r - m) / l) '' K := by
    ext s
    simp only [mem_preimage, mem_image]
    constructor
    · intro hs
      exact ⟨l * s + m, hs, by field_simp; ring⟩
    · rintro ⟨r, hr, rfl⟩
      have h1 : l * ((r - m) / l) + m = r := by field_simp; ring
      rw [h1]
      exact hr
  have hd : ∀ s ∈ (fun s => l * s + m) ⁻¹' K,
      HasDerivAt (fun s => c (l * s + m)) (l • deriv c (l * s + m)) s := fun s hs => by
    have := (h.hasDerivAt _ hs).scomp s (((hasDerivAt_id s).const_mul l).add_const m)
    simpa [Function.comp_def] using this
  refine ⟨hopen, ?_, ?_, fun s hs => h.mem_U _ hs, fun s hs => (hd s hs).deriv ▸ hd s hs, ?_⟩
  · rw [himg]
    exact h.isPreconnected.image _ (by fun_prop)
  · obtain ⟨t, ht⟩ := h.nonempty
    refine ⟨(t - m) / l, ?_⟩
    have h1 : l * ((t - m) / l) + m = t := by field_simp; ring
    show l * ((t - m) / l) + m ∈ K
    rw [h1]
    exact ht
  · intro s hs
    have hev : deriv (fun s => c (l * s + m)) =ᶠ[𝓝 s] fun s => l • deriv c (l * s + m) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun r hr => (hd r hr).deriv
    have h2 := (h.hasDerivAt_deriv _ hs).scomp s (((hasDerivAt_id s).const_mul l).add_const m)
    refine (h2.const_smul l).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [(hd s hs).deriv]
    simp [smul_smul]

end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- §4/§6 chain rule for the actual preferred-chart velocity under `s ↦ l s + m` (both sides are
`deriv`s, so no differentiability hypothesis is needed). -/
theorem vel_comp_affine_local (σ : ℝ → X) (l m t : ℝ) :
    vel (E := E) (fun s => σ (l * s + m)) t = l • vel (E := E) σ (l * t + m) := by
  simp only [vel]
  calc deriv (fun s => chartAt E (σ (l * t + m)) (σ (l * s + m))) t
      = l • deriv (fun u => chartAt E (σ (l * t + m)) (σ (u + m))) (l * t) :=
        deriv_comp_mul_left l (fun u => chartAt E (σ (l * t + m)) (σ (u + m))) t
    _ = _ := by
        rw [deriv_comp_add_const (f := fun s => chartAt E (σ (l * t + m)) (σ s)) (a := m)]

/-- §6 **affine reparametrisation of an actual space-time geodesic** at the `C²` level. -/
theorem IsSpacetimeGeodesic.comp_affine' {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {l : ℝ} (hl : l ≠ 0) (c : ℝ) :
    S.IsSpacetimeGeodesic (fun s => γ (l * s + c)) ((fun s => l * s + c) ⁻¹' I) := by
  have hcont : Continuous fun s : ℝ => l * s + c := by fun_prop
  have himg : (fun s => l * s + c) ⁻¹' I = (fun r => (r - c) / l) '' I := by
    ext s
    simp only [mem_preimage, mem_image]
    constructor
    · intro hs; exact ⟨l * s + c, hs, by field_simp; ring⟩
    · rintro ⟨r, hr, rfl⟩
      have h1 : l * ((r - c) / l) + c = r := by field_simp; ring
      rw [h1]; exact hr
  refine ⟨h.1.preimage hcont, ?_, ?_, fun t ht => ?_⟩
  · rw [himg]
    exact h.2.1.image _ (by fun_prop)
  · obtain ⟨t, ht⟩ := h.2.2.1
    refine ⟨(t - c) / l, ?_⟩
    have h1 : l * ((t - c) / l) + c = t := by field_simp; ring
    show l * ((t - c) / l) + c ∈ I
    rw [h1]; exact ht
  · obtain ⟨e, he, K, htK, hKI, hKe, hg⟩ := h.2.2.2 (l * t + c) ht
    refine ⟨e, he, (fun s => l * s + c) ⁻¹' K, htK, preimage_mono hKI,
      fun s hs => hKe _ hs, (LorentzMetricC2.IsGeodesic.comp_affine' hg hl c)⟩

/-- §4/§6 **the actual metric pairing scales by the square of a positive affine slope**. -/
theorem gA_comp_affine (σ : ℝ → X) (l m t : ℝ) :
    S.gA (fun s => σ (l * s + m)) (vel (fun s => σ (l * s + m)))
        (vel (fun s => σ (l * s + m))) t
      = l ^ 2 * S.gA σ (vel σ) (vel σ) (l * t + m) := by
  simp only [gA, vel_comp_affine_local, map_smul, smul_apply, smul_eq_mul]
  ring

/-- §4/§6 **actual proper time is invariant under a positive affine reparametrisation**. -/
theorem properTimeC2_comp_affine (σ : ℝ → X) {l : ℝ} (hl : 0 < l) (m a b : ℝ) :
    S.properTimeC2 (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l)
      = S.properTimeC2 σ a b := by
  unfold properTimeC2
  have hint : ∀ t : ℝ,
      Real.sqrt (-(S.gA (fun s => σ (l * s + m)) (vel (fun s => σ (l * s + m)))
        (vel (fun s => σ (l * s + m))) t))
        = l * Real.sqrt (-(S.gA σ (vel σ) (vel σ) (l * t + m))) := by
    intro t
    rw [S.gA_comp_affine σ l m t]
    rw [show -(l ^ 2 * S.gA σ (vel σ) (vel σ) (l * t + m))
        = l ^ 2 * -(S.gA σ (vel σ) (vel σ) (l * t + m)) by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]
  simp only [hint]
  have e1 : l * ((a - m) / l) + m = a := by field_simp; ring
  have e2 : l * ((b - m) / l) + m = b := by field_simp; ring
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_add
    (f := fun u : ℝ => Real.sqrt (-(S.gA σ (vel σ) (vel σ) u))) hl.ne']
  rw [e1, e2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]









end LorentzSpacetimeC2

end SingularityLab.Geometry


