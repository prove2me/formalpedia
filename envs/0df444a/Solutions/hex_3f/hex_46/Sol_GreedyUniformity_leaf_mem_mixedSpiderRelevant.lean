-- Prove2me | solution 1 for GreedyUniformity.leaf_mem_mixedSpiderRelevant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:10:41.951406+00:00
-- url     : https://prove2.me/submissions/048ceb46-59cd-4dd4-894e-c847a1718d1b

module
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) (r : Fin l) :
    leaf r ∈ mixedSpiderRelevant (l := l) S := by
  classical
  change leaf r ∈
    insert center
      ((S.map (mixedSpiderInnerEmbedding (k := k) (l := l))) ∪
        ((S.map (mixedSpiderOuterEmbedding (k := k) (l := l))) ∪
          ((Finset.univ : Finset (Fin l)).map
            (mixedSpiderLeafEmbedding (k := k) (l := l)))))
  rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union]
  exact Or.inr (Or.inr
    (Or.inr (Finset.mem_map.2 ⟨r, Finset.mem_univ r, rfl⟩)))
end GreedyUniformity
