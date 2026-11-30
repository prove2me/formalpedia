-- Prove2me | Definitions.hex_a2.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ChartVel
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ChartVel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:16:08.61737+00:00
-- url     : https://prove2.me/theorems/a268fd5e-00f5-56be-b432-8faf41951faf
-- title:
--   Chart Vel
-- statement:
--   Definitions and structural lemmas for Chart Vel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ChartVel.lean

import Mathlib
import Definitions.hex_d0.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarChartSemipos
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {d : ℕ}
def IsChartVel (M : CxModel P d) (e : OpenPartialHomeomorph M.Xc (Fin d → ℂ)) (z w : (Σ k, ι k) → ℂ)
    (v : Fin d → ℂ) : Prop :=
  ∃ γ : ℂ → (Σ k, ι k) → ℂ, γ 0 = z ∧ HasDerivAt γ w 0 ∧
    (∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ γ s ∧ γ s ∈ mcPts P) ∧
    HasDerivAt (fun s => e (M.proj (γ s))) v 0
namespace Line
open GroundTheory.Heights₂.Heights (CP)
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
def discL (s : ℂ) : (Σ _ : Unit, Fin 2) → ℂ := fun p => if p.2 = 0 then 1 else s
def velL : (Σ _ : Unit, Fin 2) → ℂ := fun p => if p.2 = 0 then 0 else 1
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


