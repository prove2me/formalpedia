-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.away_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:08.209004+00:00
-- url     : https://prove2.me/submissions/606b7478-0a28-4915-b6de-299c083b2f9e

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_3d.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyOnePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyOnePf
attribute [local instance] Polynomial.algebra
namespace LateralTheory.CohomologicalPurity.Thom.HtpyOnePf
theorem _root_.solution (A : Type) [CommRing A] (x : A) :
    IsLocalization.Away (C x) (Polynomial (Localization.Away x)) := by
  have := Polynomial.isLocalization (Submonoid.powers x) (Localization.Away x)
  rw [Submonoid.map_powers] at this
  exact this
end LateralTheory.CohomologicalPurity.Thom.HtpyOnePf
