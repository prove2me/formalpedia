-- Prove2me | solution 1 for EFXMultigraph.lemma_E_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:40.083973+00:00
-- url     : https://prove2.me/submissions/2829ff01-9357-4dc5-84b6-4a89eceba6ea

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Theorems.hex_e7.hex_14.Thm_EFXMultigraph_theorem_3_4

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsHeightOne U X) (t s : Fin n)
    (ht : ∃ x, Resents U X t x) (honly : ∀ x y, Resents U X x y → x = t)
    (hs : ¬ IsResented U X s) (hst : s ≠ t)
    (h1 : ∀ h, IsResented U X h →
      I.v h (U.b h t ∪ Aset U X h) < I.v h (X h) ∧
        I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) < I.v h (X h))
    (h2 : I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s))
    (h3 : ∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
      Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s)) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by
  exact theorem_3_4.1 n m I hI
