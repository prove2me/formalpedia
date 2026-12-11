-- Prove2me | solution 2 for HeisenbergSU3Chasms.ppt_complex_partial_transpose_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:09:07.008609+00:00
-- url     : https://prove2.me/submissions/97e41a6b-26e8-45b0-9ea1-6b507c01b92f

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_90.hex_25.Thm_HeisenbergSU3Chasms_sumN_double_swap

open HeisenbergSU3Chasms

theorem solution (M D : Nat)
    (Q : Nat → Nat → Nat → Nat → QComplex) (x psi : Nat → QComplex) :
    let termTB (i j a b : Nat) : Rat :=
      (qcMul (qcConj (qcMul (x i) (psi a))) (qcMul (Q i b j a) (qcMul (x j) (psi b)))).re
    let termConj (i j a b : Nat) : Rat :=
      (qcMul (qcConj (qcMul (x i) (qcConj (psi a)))) (qcMul (Q i a j b) (qcMul (x j) (qcConj (psi b))))).re
    sumN M (fun i => sumN M (fun j => sumN D (fun a => sumN D (fun b => termTB i j a b)))) =
    sumN M (fun i => sumN M (fun j => sumN D (fun a => sumN D (fun b => termConj i j a b)))) := by
  intro termTB termConj
  have hpt : ∀ i j a b, termTB i j a b = termConj i j b a := by
    intro i j a b
    dsimp only [termTB, termConj, qcMul, qcConj]
    grind
  congr 1; funext i; congr 1; funext j
  calc sumN D (fun a => sumN D (fun b => termTB i j a b))
      = sumN D (fun a => sumN D (fun b => termConj i j b a)) := by
          congr 1; funext a; congr 1; funext b; exact hpt i j a b
    _ = sumN D (fun b => sumN D (fun a => termConj i j b a)) :=
          sumN_double_swap D (fun a b => termConj i j b a)
