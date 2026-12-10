-- Prove2me | solution 1 for MIPRE.REPred.inter_v2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:39:54.762628+00:00
-- url     : https://prove2.me/submissions/c4fde7d4-4644-4904-91f2-aecbc10cf0ca

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem solution {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by
  have h := Partrec.bind (f := fun a => Part.assert (p a) fun _ => Part.some ())
    (g := fun (a : α) (_ : Unit) => Part.assert (q a) fun _ => Part.some ()) hp
    (hq.comp Computable.fst)
  refine h.of_eq fun a => ?_
  ext x
  simp [Part.assert, Part.bind, and_comm]
