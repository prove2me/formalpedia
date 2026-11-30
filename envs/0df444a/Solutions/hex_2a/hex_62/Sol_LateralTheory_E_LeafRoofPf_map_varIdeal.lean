-- Prove2me | solution 1 for LateralTheory.E.LeafRoofPf.map_varIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:07.969973+00:00
-- url     : https://prove2.me/submissions/cd641417-ab3e-4959-85e9-79ec82a7c641

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofPf
namespace LateralTheory.E.LeafRoofPf
theorem _root_.solution {d : ℕ} {C B W : Type} [CommRing C] [CommRing B] [CommRing W]
    (φ : MvPolynomial (Fin d) C →+* B) (α : B →+* W) :
    (varIdeal φ).map α = Ideal.span (Set.range fun j => α (φ (MvPolynomial.X j))) := by
  unfold varIdeal; rw [Ideal.map_span, ← Set.range_comp]; rfl
end LateralTheory.E.LeafRoofPf
