-- Prove2me | Definitions.hex_d2.hex_f3.Def_SscFieldGrowth
-- name    : SscFieldGrowth
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:53.705553+00:00
-- url     : https://prove2.me/theorems/d2f3bb3b-404c-502c-9844-11a7d4c6b03d
-- title:
--   Polynomial bounds for appending fixed-width fields
-- statement:
--   A counted loop that appends a bounded number of fields per iteration has polynomial instruction cost and an explicit bound on all occupied words.

import Definitions.hex_bb.hex_57.Def_SscChunkResources

namespace Ssc.WordCode.Resources

/-- Each round may append up to c fields of the same protected width. -/
def FieldGrowth {v} (b : Block v) (field : Fin v) (c : ℕ) := ∀ n s, 2≤n → Fits s n →
  Fits (b.proc.result s) (n+c*(s field).length)

theorem poly_fields {v} (i : Fin v) (b : Block v) (safe : i∉b.writes) (field : Fin v)
    (away : field≠i) (keeps : Proc.Preserves b.proc field) (c : ℕ) (pb : Poly b) (growth : FieldGrowth b field c) :
    Poly (Block.times i b safe) := by
  obtain ⟨f,hf⟩ := pb
  let loops := Block.times i b safe
  have bounded (xs : List Bool) (s : Store v) (n peak : ℕ) (hn : 2≤n) (hs : Fits s n)
      (count : s i=xs) (room : n+c*(s field).length*xs.length≤peak) :
      loops.proc.bound s≤(f.eval peak+5)*xs.length+3 ∧ Fits (loops.proc.result s) peak := by
    induction xs generalizing s n with
    | nil =>
      have done_ := Proc.repeat_empty _ _ (b.frame i safe) s count
      change loops.proc.result s=s ∧ loops.proc.bound s=3 at done_
      simp only [done_.1,done_.2,List.length_nil,Nat.mul_zero,Nat.zero_add,le_refl,true_and]
      exact fits_mono hs (by simpa using room)
    | cons bit xs ih =>
      let a := Function.update s i xs
      let t := b.proc.result a
      have len := hs i
      rw [count,List.length_cons] at len
      have fit : Fits a n := fits_update hs i xs (by omega)
      have w : a field=s field := Function.update_of_ne away _ _
      have next : Fits t (n+c*(s field).length) := by simpa only [w] using growth n a hn fit
      have count' : t i=xs := (b.frame _ safe a).trans (Function.update_self ..)
      have same : t field=s field := (keeps a).trans w
      rw [List.length_cons,Nat.mul_succ] at room
      have rest := ih t _ (by omega) next count' (by rw [same]; omega)
      have used := (hf peak a (by omega) (fits_mono fit (by omega))).1
      have step_ := Proc.repeat_step _ _ (b.frame i safe) s bit xs count
      change loops.proc.result s=loops.proc.result t ∧ loops.proc.bound s=b.proc.bound a+5+loops.proc.bound t at step_
      rw [step_.1,step_.2,List.length_cons,Nat.mul_succ]
      exact ⟨by omega,rest.2⟩
  let cap := Bound.add .size (.mul (.mul (.const c) .size) .size)
  let charge := Bound.mul (.add (f.substitute cap) (.const 5)) .size
  refine ⟨.add cap (.add charge (.const 3)),?_⟩
  intro n s hn hs
  have enough : n+c*(s field).length*(s i).length≤cap.eval n :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left c (hs field)) (hs i)) n
  obtain ⟨time,space⟩ := bounded (s i) s n (cap.eval n) hn hs rfl enough
  have upper : (f.eval (cap.eval n)+5)*(s i).length≤charge.eval n := by
    simpa [charge,Bound.eval] using Nat.mul_le_mul_left (f.eval (cap.eval n)+5) (hs i)
  change loops.proc.bound s≤cap.eval n+(charge.eval n+3) ∧ Fits (loops.proc.result s) (cap.eval n+(charge.eval n+3))
  exact ⟨by omega,fits_mono space (by omega)⟩

end Ssc.WordCode.Resources


