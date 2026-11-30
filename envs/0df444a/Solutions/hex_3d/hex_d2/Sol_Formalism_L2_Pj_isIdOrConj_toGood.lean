-- Prove2me | solution 1 for Formalism.L2.Pj.isIdOrConj_toGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:31.789926+00:00
-- url     : https://prove2.me/submissions/de11fe29-5439-4f66-be37-49dc96c9636b

import Definitions.hex_fa.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CBaseYPDef
import Definitions.hex_91.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSupA
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_77.hex_47.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefB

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace Formalism.L2.Pj
theorem _root_.solution (c : Coeff l) (σ : c.F →+* ℂ) : IsIdOrConj (toGood c σ) := by
  by_cases h : GoodEmb c σ
  · left; intro z
    show toGoodR c σ (toC z) = toC z
    unfold toGoodR; rw [if_pos h]; rfl
  · right; intro z
    show toGoodR c σ (toC z) = _
    unfold toGoodR; rw [if_neg h]
end Formalism.L2.Pj
