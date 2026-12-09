-- Prove2me | Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:52:53.910853+00:00
-- url     : https://prove2.me/theorems/f94367c9-19ba-51a2-a507-6b5f71b0f902
-- title:
--   Projection Mem Partial Span
-- statement:
--   Definitions and structural lemmas for Projection Mem Partial Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Proposition5Numerics
namespace PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}
variable {ι : Type} (π : σ → ι)
def pj (j : ι) (q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O) : MvPolynomial σ O →ₗ[O] MvPolynomial σ O :=
  (basisMonomials σ O).constr O
    (fun m => q (monomial (m.filter (fun v => π v = j)) 1) * monomial (m.filter (fun v => π v ≠ j)) 1)
def W (X : ι → Submodule O (MvPolynomial σ O)) (S : Finset ι) : Submodule O (MvPolynomial σ O) :=
  Submodule.span O {y | ∃ x : ι → MvPolynomial σ O, (∀ j, x j ∈ X j) ∧
    ∃ M ∈ supported O {v | π v ∉ S}, y = (∏ j ∈ S, x j) * M}
end PartialSpanProjection
end Formalism.MainNotions.Proposition5Numerics


