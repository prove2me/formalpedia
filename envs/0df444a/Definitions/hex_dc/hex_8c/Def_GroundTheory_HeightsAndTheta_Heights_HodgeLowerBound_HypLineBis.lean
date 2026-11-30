-- Prove2me | Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:01.28024+00:00
-- url     : https://prove2.me/theorems/dc8c4b1b-ed4e-4a74-a59a-1baccedf72f0
-- title:
--   Hyp Line Bis
-- statement:
--   Definitions and structural lemmas for Hyp Line Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/HypLineBis.lean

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
def FlagGenericPointValue.Statement : Prop :=
  ∀ {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) (z : (Σ k, ι k) → ℂ)
    (x : (Σ k, ι k) → Ω) (x' : (Σ k, ι k) → ℂ) (V : WedgeVals Pl Ω) (V' : WedgeVals Pl ℂ),
    (∀ p, IsValueAt D.y (x p) z (x' p)) → (∀ q m c, IsValueAt D.y (V q m c) z (V' q m c)) →
    ∀ j, ValPoly D.y z (genPtR Pl x V j) (genPtR Pl x' V' j)
namespace FlagGenericPointValue
open Line
end FlagGenericPointValue
end GroundTheory.Heights₂.Heights.LowerBoundFree


