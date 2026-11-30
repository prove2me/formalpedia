-- Prove2me | Definitions.hex_7d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineFurther
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineFurther
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:14.569486+00:00
-- url     : https://prove2.me/theorems/7d1ab04a-2023-547d-a722-e2b7baf05123
-- title:
--   Hyp Line Further
-- statement:
--   Definitions and structural lemmas for Hyp Line Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/HypLineFurther.lean

import Mathlib
import Definitions.hex_64.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
def FlagSpectrum.Statement : Prop :=
  ∀ {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (Pl : PlueckerData D.toComponentData)
    (P : IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerData D) (h : Match Pl P),
    ∀ u ∈ IndefiniteRowSideFullHecke.LowerBoundFree.flagPts P, ∃ b : ∀ τ, Fin D.N → E τ, (∀ τ, LinearIndependent Ω (b τ)) ∧
      ∀ F : MRing Pl.ιY, aeval (genPt Pl b) F = 0 →
        eval u (map (Int.castRingHom ℂ) (forget h F)) = 0
namespace FlagSpectrum
open Line IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
end FlagSpectrum
end GroundTheory.Heights₂.Heights.LowerBoundFree


