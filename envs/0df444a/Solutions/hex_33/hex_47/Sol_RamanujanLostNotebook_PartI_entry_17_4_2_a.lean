-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_4_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:10:35.535685+00:00
-- url     : https://prove2.me/submissions/552a8d02-2342-4703-9546-8ac636feb7cb

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_9f.hex_7d.Def_RNotes_PartI_Chapter17_Entry_17_4_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_4_2_a`

Title: Degree-23 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.4.2, p. 392.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_4_2.entry_17_4_2` (module `RNotes.PartI.Chapter17.Entry_17_4_2`), which proves statement `RNotes.PartI.Chapter17.e17402` of `RNotes.PartI.Chapter17.Statements` for all real parameters. This node is the first conjunct of e17402 (P^2 = Q).
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: notation. rnote's P a b = 1 - A a b - B a b, Q a b = S a b - A a b - B a b + C a b, R a b = 4 * C a b, with A, B, C the eighth roots rp (a*b) (1/8), rp ((1-a)*(1-b)) (1/8), rp (a*b*(1-a)*(1-b)) (1/8); the node's let-bound A, B, C are the radicands (C = A*B, reassociated) and P, Q, R are spelled out the same way.
Difference: rnote proves the conjunction P^2 = Q ∧ Q = R^(2/3); project to the first conjunct.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 23 a b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    let C : ℝ := A * B;
    let S : ℝ := Real.sqrt ((1 + Real.sqrt A + Real.sqrt B) / 2);
    let P : ℝ := 1 - Real.rpow A (1 / 8 : ℝ) - Real.rpow B (1 / 8 : ℝ);
    let Q : ℝ := S - Real.rpow A (1 / 8 : ℝ) - Real.rpow B (1 / 8 : ℝ) + Real.rpow C (1 / 8 : ℝ);
    (P ^ 2) = Q := by
  have hratio : (23 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((23 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (23 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 23 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  have h := RNotes.PartI.Chapter17.Entry_17_4_2.entry_17_4_2 a b
  unfold RNotes.PartI.Chapter17.e17402 at h
  have hfirst := (h hdeg).1
  unfold RNotes.PartI.Chapter17.P RNotes.PartI.Chapter17.Q
    RNotes.PartI.Chapter17.A RNotes.PartI.Chapter17.B
    RNotes.PartI.Chapter17.C RNotes.PartI.Chapter17.S
    RNotes.PartI.Chapter17.rp at hfirst
  rw [show a * b * (1 - a) * (1 - b) =
      (a * b) * ((1 - a) * (1 - b)) by ring] at hfirst
  exact hfirst
