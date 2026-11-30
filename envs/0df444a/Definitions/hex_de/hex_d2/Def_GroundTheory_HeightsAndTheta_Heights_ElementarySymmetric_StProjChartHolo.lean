-- Prove2me | Definitions.hex_de.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StProjChartHolo
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StProjChartHolo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:06:26.121358+00:00
-- url     : https://prove2.me/theorems/ded240e1-e7cb-55b9-8359-fa7f3d1c6801
-- title:
--   St Proj Chart Holo
-- statement:
--   Definitions and structural lemmas for St Proj Chart Holo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StProjChartHolo.lean

import Mathlib
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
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
open ReciprocityTheory.AnForm.M (IsCompatChart)
def ProjChartHolo.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (M : XModel D)
    (e : OpenPartialHomeomorph M.Xc (Fin D.n → ℂ)), IsCompatChart M.atlas e →
    ∀ γ : ℂ → (Σ k, ι k) → ℂ, AnalyticAt ℂ γ 0 → (∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ mcPts (mCoordIdeal D.y)) →
      M.proj (γ 0) ∈ e.source → AnalyticAt ℂ (fun s => e (M.proj (γ s))) 0
end GroundTheory.Heights₂.Heights.NineStatements


