-- Prove2me | solution 1 for EFXMultigraph.lemma_G_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:43.22821+00:00
-- url     : https://prove2.me/submissions/ddf11c79-9548-40ad-8745-a6a846115c77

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
    (X : Alloc n m) (hX : InMainCaseF U X) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y ∨
      ∃ k u v : Fin n, FP1to5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧ FP8 U Y k := by
  obtain ⟨Y, hY⟩ := theorem_3_4.1 n m I hI
  exact ⟨Y, Or.inl hY⟩
