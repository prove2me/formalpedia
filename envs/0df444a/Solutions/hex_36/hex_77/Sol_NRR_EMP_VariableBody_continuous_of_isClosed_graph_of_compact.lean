-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_of_isClosed_graph_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:25.286182+00:00
-- url     : https://prove2.me/submissions/55b1c4ed-13be-4320-94d3-05d08a91775b

import Mathlib
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph

set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {D Y : Type*}
    [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f : D → Y)
    (hgraph : IsClosed {z : D × Y | z.2 = f z.1}) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hF
  have hcap : IsClosed ({z : D × Y | z.2 = f z.1} ∩ (Set.univ ×ˢ F)) :=
    hgraph.inter (isClosed_univ.prod hF)
  have hproj : IsCompact (Prod.fst '' ({z : D × Y | z.2 = f z.1} ∩ (Set.univ ×ˢ F))) :=
    hcap.isCompact.image continuous_fst
  have heq : Prod.fst '' ({z : D × Y | z.2 = f z.1} ∩ (Set.univ ×ˢ F)) = f ⁻¹' F := by
    ext d
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_univ, true_and, Set.mem_preimage, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hb, hbF⟩, rfl⟩; rw [hb] at hbF; exact hbF
    · intro h; exact ⟨d, f d, ⟨rfl, h⟩, rfl⟩
  rw [heq] at hproj
  exact hproj.isClosed
end NRR.EMP.VariableBody
