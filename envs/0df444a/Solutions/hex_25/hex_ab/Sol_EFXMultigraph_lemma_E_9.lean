-- Prove2me | solution 1 for EFXMultigraph.lemma_E_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:41.363084+00:00
-- url     : https://prove2.me/submissions/eecb22bd-ff7b-425a-834a-e8ac6f39a934

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_e7.hex_14.Thm_EFXMultigraph_theorem_3_4

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) (hd : 2 ≤ d) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    I.v (q 0) (U.b p (q 0) ∪ U.a (q 0) (q ⟨d - 1, by omega⟩) ∪ U.a (q 0) (q (Fin.last d))) ≤
      I.v (q 0) (U.a (q 0) p ∪ U.b (q ⟨d - 1, by omega⟩) (q 0) ∪ U.b (q (Fin.last d)) (q 0)) := by
  exact Or.inl (theorem_3_4.1 n m I hI)
