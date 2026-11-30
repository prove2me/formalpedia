-- Prove2me | solution 1 for FongoSync.length_filter_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T08:04:46.262587+00:00
-- url     : https://prove2.me/submissions/a35a76f1-a2a8-4d5e-8572-1e9aae7c60ec

import Definitions.hex_73.hex_4f.Def_FongoSync_View
import Definitions.hex_f2.hex_2c.Def_FongoSync_Run
import Theorems.hex_91.hex_c8.Thm_FongoSync_Connected_nil


set_option autoImplicit false
open FongoSync
open Classical
variable (sc : Schema) (inp : Inputs)
namespace FongoSync
theorem _root_.solution {l : List Gid} {p q : Gid → Bool} (hpq : ∀ x ∈ l, p x → q x) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih fun x hx => hpq x (.tail _ hx)
    have ha := hpq a (.head _)
    cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega
end FongoSync
