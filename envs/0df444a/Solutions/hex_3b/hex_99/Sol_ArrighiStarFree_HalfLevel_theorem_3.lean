-- Prove2me | solution 1 for ArrighiStarFree.HalfLevel.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-29T23:49:50.256776+00:00
-- url     : https://prove2.me/submissions/a9266a83-f8a1-484c-ab11-761d0c151f45
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_77.hex_09.Thm_ArrighiStarFree_HalfLevel_lemma_4
import Theorems.hex_ff.hex_47.Thm_ArrighiStarFree_HalfLevel_lemma_6

namespace ArrighiStarFree.HalfLevel

private theorem forgetUnary {dfa : Bool} :
    (intersectionProblem dfa true).domain ⊆ (intersectionProblem dfa false).domain :=
  fun _ ⟨I, hx, hI⟩ => ⟨I, hx, hI.1, hI.2.1, fun h => Bool.noConfusion h⟩

private theorem liftUnary {C : PromiseProblem → Prop} {comp : (List Bool → List Bool) → Prop}
    {dfa : Bool} (h : HardFor C comp (intersectionProblem dfa true)) :
    HardFor C comp (intersectionProblem dfa false) :=
  fun A hA => (h A hA).elim fun f hf =>
    ⟨f, hf.1, fun x => ⟨forgetUnary (hf.2 x).1, (hf.2 x).2⟩⟩

end ArrighiStarFree.HalfLevel

open ArrighiStarFree.HalfLevel

theorem solution :
    NLComplete (intersectionProblem false false) ∧
    NLHard (intersectionProblem false true) ∧
    LComplete (intersectionProblem true false) :=
  ⟨⟨lemma_6.1, liftUnary lemma_4.1.1, liftUnary lemma_4.1.2⟩, lemma_4.1,
    ⟨lemma_6.2, liftUnary lemma_4.2.1, liftUnary lemma_4.2.2⟩⟩
