-- Prove2me | Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:46.570554+00:00
-- url     : https://prove2.me/theorems/aa22adf8-e2e2-4975-bfab-7015a028c4f5
-- title:
--   Hyp Line Alt
-- statement:
--   Definitions and structural lemmas for Hyp Line Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/HypLineAlt.lean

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
def FlagGenericPointScale.Statement : Prop :=
  ∀ {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) {R : Type} [CommRing R]
    (x : (Σ k, ι k) → R) (V : WedgeVals Pl R) (α : K ⊕ (Ψ × Fin (D.N - 1)) → R), (∀ β, IsUnit (α β)) →
    ∀ F : MRing Pl.ιY,
      aeval (genPtR Pl (fun p => α (Sum.inl p.1) * x p) (fun q m c => α (Sum.inr q) * V q m c)) F = 0 ↔
        aeval (genPtR Pl x V) F = 0
namespace FlagGenericPointScale
open Line
end FlagGenericPointScale
end GroundTheory.Heights₂.Heights.LowerBoundFree


