-- Prove2me | Definitions.hex_7b.hex_32.Def_CombOpt_TutteBerge_Multigraph_IsPerfectMatching
-- name    : CombOpt_TutteBerge_Multigraph_IsPerfectMatching
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-10-30T22:05:11.523589+00:00
-- url     : https://prove2.me/theorems/7b32ff80-9455-473f-8ddd-2f67cf1d5e6d
-- title:
--   Perfect matching
-- statement:
--   A **perfect matching** of $G$ is a matching that covers every node of $G$.
-- source:
--   Cook, Cunningham, Pulleyblank & Schrijver, Combinatorial Optimization (Wiley, 1998), §5.1, p. 127 (PDF p. 135)

import Mathlib
import Definitions.hex_f8.hex_26.Def_CombOpt_TutteBerge_Multigraph
import Definitions.hex_57.hex_fa.Def_CombOpt_TutteBerge_Multigraph_IsMatching
import Definitions.hex_e5.hex_66.Def_CombOpt_TutteBerge_Multigraph_Covers

namespace CombOpt.TutteBerge

/-- **A perfect matching.**
Cook, Cunningham, Pulleyblank & Schrijver, *Combinatorial Optimization* (Wiley, 1998), §5.1, p. 127 (PDF p. 135): "A *perfect* matching is one that covers all the nodes." -/
def Multigraph.IsPerfectMatching {V E : Type*} (G : Multigraph V E) (M : Set E) : Prop :=
  G.IsMatching M ∧ ∀ v : V, G.Covers M v

end CombOpt.TutteBerge


