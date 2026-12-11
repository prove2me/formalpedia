-- Prove2me | Definitions.hex_53.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_NullNormalPair
-- name    : SingularityLab_C2ProofContext_Geometry_NullNormalPair
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:28:25.115765+00:00
-- url     : https://prove2.me/theorems/53c67a68-f6e1-5c94-9bb5-f43f65316907
-- title:
--   Singularity Theorems II: NullNormalPair construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.NullNormalPair`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.IsLorentzian.null_normal_dichotomy`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/NullNormalPair.lean, retained whole commands within lines 124–175. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/NullNormalPair.lean#L124-L175. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_69.hex_1c.Def_SingularityLab_C2ProofContext_Geometry_NullSurface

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
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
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
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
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
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]





namespace LorentzMetric



end LorentzMetric

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)









end LorentzSpacetime



namespace IsLorentzian

variable {b : E →L[ℝ] E →L[ℝ] ℝ}

/-- **Exactly two null normal directions**: for a spacelike 2-plane `D(F₂)` of a 4-dimensional
Lorentzian space and two null normals `k, l` with `b(k,l) = −1`, every null normal vector is a
multiple of `k` or of `l`. -/
theorem null_normal_dichotomy (hb : IsLorentzian b) (hE : Module.finrank ℝ E = 4)
    [FiniteDimensional ℝ F₂] (hF : Module.finrank ℝ F₂ = 2) {D : F₂ →L[ℝ] E}
    (hD : Function.Injective D) {k l : E} (hkk : b k k = 0) (hll : b l l = 0) (hkl : b k l = -1)
    (hkD : ∀ u, b k (D u) = 0) (hlD : ∀ u, b l (D u) = 0) {n : E} (hnD : ∀ u, b n (D u) = 0)
    (hnn : b n n = 0) : (∃ α : ℝ, n = α • k) ∨ ∃ β : ℝ, n = β • l := by
  classical
  set B := Module.finBasisOfFinrankEq ℝ F₂ hF
  have hlk : b l k = -1 := by rw [hb.symm]; exact hkl
  have hli : LinearIndependent ℝ ![D (B 0), D (B 1), k, l] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp [Fin.sum_univ_four] at hg
    have h3 : g 3 = 0 := by
      have := congrArg (b k) hg
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hkD, hkk, hkl] at this
      linarith
    have h2 : g 2 = 0 := by
      have := congrArg (b l) hg
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hlD, hll, hlk] at this
      linarith
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hg
    have hD0 : D (g 0 • B 0 + g 1 • B 1) = D 0 := by
      rw [map_zero D, map_add, map_smul, map_smul]; exact hg
    have hB := (Fintype.linearIndependent_iff.1 B.linearIndependent) ![g 0, g 1] (by
      simpa [Fin.sum_univ_two] using hD hD0)
    intro i
    fin_cases i
    · simpa using hB 0
    · simpa using hB 1
    · exact h2
    · exact h3
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hE])
  have hm0 : ∀ i, b (n + b n l • k + b n k • l) (![D (B 0), D (B 1), k, l] i) = 0 := by
    intro i
    fin_cases i <;>
      simp [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        hkD, hlD, hnD, hkk, hll, hkl, hlk]
  have hm : n + b n l • k + b n k • l = 0 := hb.eq_zero_of_forall fun w => by
    have h := LinearMap.ext_on_range
      (f := ((b (n + b n l • k + b n k • l) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) (g := 0) hspan
      (fun i => by simpa using hm0 i)
    simpa using congrArg (fun F => F w) h
  obtain ⟨α, β, hn⟩ : ∃ α β : ℝ, n = α • k + β • l :=
    ⟨-b n l, -b n k, by rw [neg_smul, neg_smul, ← sub_eq_zero, ← hm]; abel⟩
  rw [hn, symm_form_comb hb.1, hkk, hll, hkl] at hnn
  have hαβ : α * β = 0 := by linarith
  rcases mul_eq_zero.1 hαβ with h | h
  · exact Or.inr ⟨β, by rw [hn, h, zero_smul, zero_add]⟩
  · exact Or.inl ⟨α, by rw [hn, h, zero_smul, add_zero]⟩



end IsLorentzian



namespace LorentzMetric

variable {M : LorentzMetric E}

namespace NullNormalPatch

variable (P : M.NullNormalPatch F₂)



variable {f : F₂ → ℝ} {hf : ContDiffOn ℝ (⊤ : ℕ∞) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y}








end NullNormalPatch

end LorentzMetric

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

section rescale

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  (P : (S.metric e he).NullNormalPatch F₂) {f : F₂ → ℝ} {hf : ContDiffOn ℝ (⊤ : ℕ∞) f P.V}
  {hpos : ∀ y ∈ P.V, 0 < f y}











end rescale

section future

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}







end future

end LorentzSpacetime

end SingularityLab.Geometry


