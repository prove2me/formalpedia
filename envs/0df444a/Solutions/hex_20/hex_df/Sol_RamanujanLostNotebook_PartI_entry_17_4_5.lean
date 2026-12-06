-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:26:46.720683+00:00
-- url     : https://prove2.me/submissions/c17e618c-7711-40cc-850f-b6b4bf46956d

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_7e.hex_1d.Def_RNotes_PartI_Chapter17_Entry_17_4_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_4_5`

Title: Degree-71 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.4.5, p. 393.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_4_5.entry_17_4_5` (module `RNotes.PartI.Chapter17.Entry_17_4_5`), which proves statement `RNotes.PartI.Chapter17.e17405` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: notation. rnote's P a b = 1 - A a b - B a b, Q a b = S a b - A a b - B a b + C a b, R a b = 4 * C a b, with A, B, C the eighth roots rp (a*b) (1/8), rp ((1-a)*(1-b)) (1/8), rp (a*b*(1-a)*(1-b)) (1/8); the node's let-bound A, B, C are the radicands (C = A*B, reassociated) and P, Q, R are spelled out the same way.
Difference: none in the equation itself.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 71 a b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    let C : ℝ := A * B;
    let S : ℝ := Real.sqrt ((1 + Real.sqrt A + Real.sqrt B) / 2);
    let P : ℝ := 1 - Real.rpow A (1 / 8 : ℝ) - Real.rpow B (1 / 8 : ℝ);
    let Q : ℝ := S - Real.rpow A (1 / 8 : ℝ) - Real.rpow B (1 / 8 : ℝ) + Real.rpow C (1 / 8 : ℝ);
    let R : ℝ := 4 * Real.rpow C (1 / 8 : ℝ);
    ((P ^ 2) - Q) = (P * (Real.rpow R (1 / 3 : ℝ))) := by
  have hratio : (71 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((71 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (71 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 71 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  have h := RNotes.PartI.Chapter17.Entry_17_4_5.entry_17_4_5 a b
  unfold RNotes.PartI.Chapter17.e17405 at h
  have he := h hdeg
  unfold RNotes.PartI.Chapter17.P RNotes.PartI.Chapter17.Q
    RNotes.PartI.Chapter17.R RNotes.PartI.Chapter17.A
    RNotes.PartI.Chapter17.B RNotes.PartI.Chapter17.C
    RNotes.PartI.Chapter17.S RNotes.PartI.Chapter17.rp at he
  rw [show a * b * (1 - a) * (1 - b) =
      (a * b) * ((1 - a) * (1 - b)) by ring] at he
  exact he
