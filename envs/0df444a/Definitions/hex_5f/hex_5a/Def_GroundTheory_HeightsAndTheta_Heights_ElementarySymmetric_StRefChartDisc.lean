-- Prove2me | Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:15:49.060886+00:00
-- url     : https://prove2.me/theorems/5f5afd4e-438d-57a5-a265-fea63bca09c4
-- title:
--   St Ref Chart Disc
-- statement:
--   Definitions and structural lemmas for St Ref Chart Disc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StRefChartDisc.lean

import Mathlib
import Definitions.hex_de.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StProjChartHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
def RefChartDisc.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (M : XModel D)
    (S : LogLogRegularisationSetting M D.Xo (muLine H)) (k : Fin S.R.N) (γ : ℂ → (Σ k, ι k) → ℂ), AnalyticAt ℂ γ 0 →
    (∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ mcPts (mCoordIdeal D.y)) → M.proj (γ 0) ∈ (S.R.chart k).source →
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        Real.log (S.ref.h (γ s)) = S.R.q k (S.R.chart k (M.proj (γ s))) - (G s).re
end GroundTheory.Heights₂.Heights.NineStatements


