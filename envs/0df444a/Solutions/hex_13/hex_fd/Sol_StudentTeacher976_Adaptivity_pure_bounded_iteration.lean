-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.pure_bounded_iteration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:17.363138+00:00
-- url     : https://prove2.me/submissions/fba6ca45-af83-4ce5-9649-9a7b08cb3ee3

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

private theorem fold_ticks {α : Type} (f : α → α) (s : α) (n : ℕ) :
    (List.replicate n ()).foldl (fun st _ => f st) s=(f^[n]) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,Function.iterate_succ_apply]

theorem solution (α : Type) (enc : α ↪ List Bool) (f : α → α)
    (hf : ComputableTidilyInPolyTime f enc enc)
    (prep : Word → ℕ × α)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary enc))
    (B : Polynomial ℕ)
    (hsize : ∀ x : Word, ∀ j≤(prep x).1,
      (enc ((f^[j]) (prep x).2)).length≤B.eval x.length) :
    ComputableTidilyInPolyTime
      (fun x : Word => (f^[(prep x).1]) (prep x).2) encBits enc := by
  have hcount := (ComputableTidilyInPolyTime.fst encUnary enc).comp hp
  have hinit := (ComputableTidilyInPolyTime.snd encUnary enc).comp hp
  have hlist : ComputableTidilyInPolyTime
      (fun x : Word => List.replicate (prep x).1 ()) encBits (encList encUnit) :=
    ComputableTidilyInPolyTime.replicate hcount (ComputableTidilyInPolyTime.const ())
  have hstep := hf.comp (ComputableTidilyInPolyTime.fst enc encUnit)
  have hB := (ComputableTidilyInPolyTime.unary_eval B).comp
    ComputableTidilyInPolyTime.length_bits
  have hfold : ComputableTidilyInPolyTime
      (fun x : Word => (List.replicate (prep x).1 ()).foldl (fun st _ => f st) (prep x).2)
      encBits enc := by
    apply ComputableTidilyInPolyTime.foldl' hlist hinit hstep hB.polyBounded
    intro x j hj
    simp only [List.length_replicate] at hj
    rw [List.take_replicate,Nat.min_eq_left hj,fold_ticks]
    exact hsize x j hj
  apply hfold.of_enc_eq
  intro x
  rw [fold_ticks]
end
