-- Prove2me | Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:12.003726+00:00
-- url     : https://prove2.me/theorems/43dec6e8-e945-5775-91f9-a8ef95cf8ea0
-- title:
--   Continuous Root Coords
-- statement:
--   Definitions and structural lemmas for Continuous Root Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
section Meas2
variable {k r : ℕ} {κ τ : ℝ}
def scC {P : Type*} [Fintype P] (lam : P → ℝ) : (P → ℂ) →ₗ[ℝ] (P → ℂ) :=
  LinearMap.pi fun p => (lam p • LinearMap.id) ∘ₗ LinearMap.proj p
end Meas2
end Formalism.MainNotions.FrameBoundFromBesselTorus


