-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.containmentRatio_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:36:11.322446+00:00
-- url     : https://prove2.me/submissions/4a67661f-e7ba-4dab-8d2b-f021cc00ffae

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (F : Finset E) : 0 ≤ G.containmentRatio F := by
  apply div_nonneg <;> exact_mod_cast Nat.zero_le _
end SquareMaximality.Multigraph.LabeledMultigraph
