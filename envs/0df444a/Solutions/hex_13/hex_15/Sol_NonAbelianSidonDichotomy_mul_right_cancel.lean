-- Prove2me | solution 1 for NonAbelianSidonDichotomy.mul_right_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:46:04.912024+00:00
-- url     : https://prove2.me/submissions/19557214-e36b-478e-adcd-ee20fbfd16c8

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {G : Type} (Gops : GroupOps G) {a b c : G}
    (h : Gops.mul a c = Gops.mul b c) : a = b := by
  have h1 := congrArg (fun x => Gops.mul x (Gops.inv c)) h
  rw [Gops.mul_assoc, Gops.mul_assoc, Gops.mul_inv, Gops.mul_one, Gops.mul_one] at h1
  exact h1
