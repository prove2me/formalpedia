-- Prove2me | solution 1 for LangtonsAnt.nsmul_keeps
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:36.396042+00:00
-- url     : https://prove2.me/submissions/3f869346-ce83-4462-b57a-02dbbc7eb988

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany

open LangtonsAnt in
theorem solution {f : Cell → Prop} {u : Cell} (h : ∀ p, f p → f (p + u)) :
    ∀ (j : Nat) (p : Cell), f p → f (p + Cell.nsmul j u)
| 0, p, hp => by
    rw [Cell.add_nsmul_zero]
    exact hp
  | j + 1, p, hp => by
    rw [Cell.nsmul_succ]
    exact solution h j (p + u) (h p hp)
