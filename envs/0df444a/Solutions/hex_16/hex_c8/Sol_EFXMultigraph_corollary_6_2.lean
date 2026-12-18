-- Prove2me | solution 1 for EFXMultigraph.corollary_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:16.883839+00:00
-- url     : https://prove2.me/submissions/c8869932-f822-467e-b1a2-a71c01eb20a4

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseA U X) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by
  obtain ⟨A, p, hA⟩ := lemma_6_1
  obtain ⟨hS, i, j, k, l, hnd, hki, hlj, hj, hi⟩ := hX
  refine ⟨_, (hA n m I U X hI ⟨hS.2, k, i, l, j, ?_, hki, hlj, hj, hi⟩).1⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at hnd ⊢
  grind
