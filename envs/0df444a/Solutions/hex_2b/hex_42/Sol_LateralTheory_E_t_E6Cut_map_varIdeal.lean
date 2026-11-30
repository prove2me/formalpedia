-- Prove2me | solution 1 for LateralTheory.E.t_E6Cut.map_varIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:25:33.669492+00:00
-- url     : https://prove2.me/submissions/41c49259-71cc-4281-b8e1-d7564ab43e52

import Definitions.hex_7d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterESix
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E6Cut
namespace LateralTheory.E.t_E6Cut
theorem _root_.solution {d : ℕ} {C B W : Type} [CommRing C] [CommRing B] [CommRing W] (φ : MvPolynomial (Fin d) C →+* B)
    (α : B →+* W) : (varIdeal φ).map α = Ideal.span (Set.range fun j => α (φ (MvPolynomial.X j))) := by
  rw [varIdeal, Ideal.map_span, ← Set.range_comp]; rfl
end LateralTheory.E.t_E6Cut
