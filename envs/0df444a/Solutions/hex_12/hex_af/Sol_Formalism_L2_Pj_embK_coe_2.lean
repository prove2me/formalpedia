-- Prove2me | solution 2 for Formalism.L2.Pj.embK_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:05.693487+00:00
-- url     : https://prove2.me/submissions/e2242681-3c51-4a8c-a42c-66fd33cf43dd

import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {l : Level H} (c : Coeff l)
theorem solution (τ : E →+* ℂ) (a : 𝓞 E) : ((embK c τ a : c.F) : ℂ) = τ (a : E) := by 
  rfl
