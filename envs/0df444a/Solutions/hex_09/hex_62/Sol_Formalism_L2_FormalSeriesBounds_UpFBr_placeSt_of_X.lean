-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.placeSt_of_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:46:25.662555+00:00
-- url     : https://prove2.me/submissions/f7874c1f-ad54-4df0-a5e9-44fe68d3e606

import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
import Definitions.hex_b2.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPl
import Definitions.hex_d1.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPlB
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution (h : Pl.PlaceCriterionOfIdempotent) : PlaceSt := by
  intro l _ OE _ _ _ _ _ R _ _ _ _ _ hl hd d _ em h1 h2 h3
  obtain ⟨e, he1, he2, he3, iN, t, jj, hj, ht, b, hb⟩ := h l OE R hl hd d em h1 h2 h3
  exact ⟨⟨e, he1, he2, he3⟩, iN, t, jj, hj, ht, b, hb⟩
end Formalism.L2.FormalSeriesBounds.UpFBr
