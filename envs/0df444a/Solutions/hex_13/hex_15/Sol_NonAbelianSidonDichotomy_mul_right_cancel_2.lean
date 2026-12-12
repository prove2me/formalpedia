-- Prove2me | solution 2 for NonAbelianSidonDichotomy.mul_right_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:47:15.404515+00:00
-- url     : https://prove2.me/submissions/a5efe3ec-1876-4c04-bb3d-b3c86f104b15

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy
theorem solution {G : Type} (Gops : GroupOps G) {a b c : G}
    (h : Gops.mul a c = Gops.mul b c) : a = b := by
  have h2 := congrArg (fun x => Gops.mul x (Gops.inv c)) h
  simp only [Gops.mul_assoc, Gops.mul_inv, Gops.mul_one] at h2
  exact h2
