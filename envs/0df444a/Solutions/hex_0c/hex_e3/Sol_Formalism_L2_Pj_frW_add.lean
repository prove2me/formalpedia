-- Prove2me | solution 1 for Formalism.L2.Pj.frW_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T10:17:00.758418+00:00
-- url     : https://prove2.me/submissions/8776778e-c5c0-4db6-8930-327b1745aa7a

import Definitions.hex_d0.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompData
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Theorems.hex_e9.hex_c4.Thm_Formalism_L2_Pj_exZ_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution (δ : Ix Dw → ℤ) (G G' : WTZ E) : frW δ (G + G') = frW δ G + frW δ G' := by
  simp only [frW, exZ_add, add_mul, Finset.sum_add_distrib]
end Formalism.L2.Pj
