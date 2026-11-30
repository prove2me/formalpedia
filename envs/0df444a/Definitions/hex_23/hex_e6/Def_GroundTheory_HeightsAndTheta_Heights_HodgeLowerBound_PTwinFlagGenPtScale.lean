-- Prove2me | Definitions.hex_23.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtScale
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtScale
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:52:30.828735+00:00
-- url     : https://prove2.me/theorems/23e66c27-db09-4e36-bc09-99319d1ad574
-- title:
--   PTwin Flag Gen Pt Scale
-- statement:
--   Definitions and structural lemmas for PTwin Flag Gen Pt Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtScale.lean

import Mathlib
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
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
namespace FlagGenericPointScale
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {R : Type} [CommRing R]
def scaleHom (D : ComponentData II Ψ K ι Ω E) (s : K ⊕ (Ψ × Fin (D.N - 1)) → R) :
    MvPolynomial (GV D) R →ₐ[R] MvPolynomial (GV D) R :=
  aeval (Sum.elim (fun β => C (s β) * X (Sum.inl β)) (fun g => X (Sum.inr g)))
end FlagGenericPointScale
end GroundTheory.Heights₂.Heights.LowerBoundFree


