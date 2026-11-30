-- Prove2me | solution 1 for BooleanGradient.idempotent_and_residual_stalls
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:25:30.175734+00:00
-- url     : https://prove2.me/submissions/584a6d0c-e489-4fac-99d4-751cb390a04d

import Definitions.hex_ad.hex_c3.Def_B66P0617

open BooleanGradient

private theorem delta_sq {ι R : Type} [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2]
    (v : ι → R) (p : Poly ι) : eval v (delta (delta p)) = eval v (delta p) := by
  induction p with
  | zero => rfl
  | one => rfl
  | var i => simp only [delta, eval]; grind
  | add p q hp hq => simp only [delta, eval, hp, hq]
  | mul p q hp hq => simp only [delta, eval, hp, hq]; grind

private theorem delta_mem {ι R : Type} [Lean.Grind.CommRing R] (v : ι → R) (p : Poly ι) :
    InIdeal v (eval v (delta p)) := by
  induction p with
  | zero | one => exact .zero
  | var i => exact .generator i
  | add p q hp hq => exact .add hp hq
  | mul p q hp hq =>
    simp only [delta, eval]
    have h : eval v (delta p) * eval v q = eval v q * eval v (delta p) := by grind
    rw [h]; exact .add (.scale _ hp) (.scale _ hq)

private theorem residual_mem_square {ι R : Type} [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2]
    (v : ι → R) (t : List (ι × Poly ι)) : InSquare v (eval v (residual (idealSum t))) := by
  induction t with
  | nil => simpa only [idealSum,residual,delta,eval,Lean.Grind.AddCommMonoid.zero_add] using (InSquare.zero (v:=v))
  | cons a t ih =>
    obtain ⟨i,q⟩ := a
    have ident : eval v (residual (idealSum ((i,q)::t))) =
        eval v (delta q) * (v i * v i + v i) + eval v (residual (idealSum t)) := by
      simp only [idealSum,residual,delta,eval]; grind
    rw [ident]; exact .add (.product (delta_mem v q) (.generator i)) ih

theorem solution {ι R : Type} [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2]
    (v : ι → R) (p : BooleanGradient.Poly ι) :
    BooleanGradient.eval v (BooleanGradient.delta (BooleanGradient.delta p)) = BooleanGradient.eval v (BooleanGradient.delta p) ∧
    BooleanGradient.eval v (BooleanGradient.delta (BooleanGradient.residual p)) = 0 ∧
    BooleanGradient.eval v (BooleanGradient.residual (BooleanGradient.residual p)) = BooleanGradient.eval v (BooleanGradient.residual p) ∧
    (∀ t : List (ι × BooleanGradient.Poly ι), BooleanGradient.InSquare v (BooleanGradient.eval v (BooleanGradient.residual (BooleanGradient.idealSum t)))) := by
  have h := delta_sq v p
  refine ⟨h, ?_, ?_, residual_mem_square v⟩ <;> simp only [residual, delta, eval, h] <;> grind
