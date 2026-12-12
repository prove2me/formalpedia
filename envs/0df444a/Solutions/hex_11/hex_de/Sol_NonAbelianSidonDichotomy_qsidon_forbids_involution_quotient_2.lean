-- Prove2me | solution 2 for NonAbelianSidonDichotomy.qsidon_forbids_involution_quotient
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:49:17.675659+00:00
-- url     : https://prove2.me/submissions/bcb518c5-fd2f-414d-b67f-648d887db66b

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy
theorem solution {G : Type} (Gops : GroupOps G) (A : G → Prop)
    (hQ : IsLSidon Gops A) (a b : G) (ha : A a) (hb : A b) (hab : a ≠ b) :
    Gops.mul (Gops.mul a (Gops.inv b)) (Gops.mul a (Gops.inv b)) ≠ Gops.one := by
  intro h
  have h1 := inv_unique Gops h
  rw [inv_mul_rev, inv_inv_eq] at h1
  have := hQ a b b a ha hb hb ha hab (Ne.symm hab) h1
  exact hab this.1
