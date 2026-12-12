-- Prove2me | solution 1 for NonAbelianSidonDichotomy.qsidon_forbids_involution_quotient
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:46:44.590251+00:00
-- url     : https://prove2.me/submissions/fa0fb1a2-de6d-4be7-9872-d5ffbed49b01

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {G : Type} (Gops : GroupOps G) (A : G → Prop)
    (hQ : IsLSidon Gops A) (a b : G) (ha : A a) (hb : A b) (hab : a ≠ b) :
    Gops.mul (Gops.mul a (Gops.inv b)) (Gops.mul a (Gops.inv b)) ≠ Gops.one := by
  intro hsq
  have hinv_eq : Gops.mul a (Gops.inv b) = Gops.inv (Gops.mul a (Gops.inv b)) := inv_unique Gops hsq
  have hba : Gops.inv (Gops.mul a (Gops.inv b)) = Gops.mul b (Gops.inv a) := by
    rw [inv_mul_rev, inv_inv_eq]
  rw [hba] at hinv_eq
  have hres := hQ a b b a ha hb hb ha hab (fun h => hab h.symm) hinv_eq
  exact hab hres.1
