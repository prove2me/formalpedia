-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.span_range_mul_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:52.913907+00:00
-- url     : https://prove2.me/submissions/6ed55779-0f56-4e2c-a6fa-d88ab1b6bcfe

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_c8.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_OffContLocKnxPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {A : Type} [CommRing A] {r : ℕ} (x : Fin r → A) (f : A) :
    Ideal.span (Set.range x) * Ideal.span {f} = Ideal.span (Set.range (fun k => x k * f)) := by
  rw [Ideal.span_mul_span', Set.mul_singleton, ← Set.range_comp]
  rfl
end LateralTheory.CohomologicalPurity
