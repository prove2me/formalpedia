-- Prove2me | solution 1 for LangtonsAnt.mem_posList
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:54.300065+00:00
-- url     : https://prove2.me/submissions/1f9aded7-18e5-414d-ba48-33bea5ba6b8d

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution : ∀ (n : Nat) (σ : State) (j : Nat), j < n → (run j σ).pos ∈ posList n σ
| 0, _, _, h => by omega
  | n + 1, σ, 0, _ => List.mem_cons_self
  | n + 1, σ, j + 1, h => by
    show (run j (step σ)).pos ∈ σ.pos :: posList n (step σ)
    exact List.mem_cons_of_mem _ (solution n (step σ) j (by omega))
