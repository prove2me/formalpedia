-- Prove2me | Definitions.hex_cf.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:11.607454+00:00
-- url     : https://prove2.me/theorems/cfc007c8-f6ab-51fd-9950-ad4bf63401e0
-- title:
--   St Proj Holo Local
-- statement:
--   Definitions and structural lemmas for St Proj Holo Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StProjHoloLocal.lean

import Mathlib
import Definitions.hex_25.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarLeviChart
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
def ProjHoloLocal.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (M : XModel D)
    (e : OpenPartialHomeomorph M.Xc (Fin D.n → ℂ)), ReciprocityTheory.AnForm.M.IsCompatChart M.atlas e →
    ∀ z ∈ mcPts (mCoordIdeal D.y), M.proj z ∈ e.source →
      ∃ W : Set ((Σ k, ι k) → ℂ), IsOpen W ∧ z ∈ W ∧ ∃ F : ((Σ k, ι k) → ℂ) → Fin D.n → ℂ,
        DifferentiableOn ℂ F W ∧
          ∀ z' ∈ W ∩ mcPts (mCoordIdeal D.y), M.proj z' ∈ e.source ∧ e (M.proj z') = F z'
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


