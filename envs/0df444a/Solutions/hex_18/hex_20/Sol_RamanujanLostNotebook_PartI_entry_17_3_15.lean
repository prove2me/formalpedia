-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_15
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:21:07.347356+00:00
-- url     : https://prove2.me/submissions/a4636157-b5b8-4abd-ab44-2098472b02a1

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_ea.hex_cc.Def_RNotes_PartI_Chapter17_Entry_17_3_15
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_15`

Title: Common-base degree-three and degree-five identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.15, p. 388, eq. (17.3.1).
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_15.entry_17_3_15` (module `RNotes.PartI.Chapter17.Entry_17_3_15`), which proves statement `RNotes.PartI.Chapter17.e17315` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree 3 g a and ch17Degree 5 g b, i.e. n * ch17K (1 - x) / ch17K x = ch17K (1 - y) / ch17K y, with separate bounds on g, a, b; rnote's hypothesis is Degree n x y = (0 < x < 1, 0 < y < 1, nome y = nome x ^ n) with nome x = exp (-pi * K (1 - x) / K x). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: rnote's hypothesis is (∃ g, Degree 3 g a ∧ Degree 5 g b); the node takes g explicitly with 0 < g < 1, which supplies the witness.
Difference: notation. rnote's A a b, B a b, C a b are the eighth roots rp (a*b) (1/8), rp ((1-a)*(1-b)) (1/8), rp (a*b*(1-a)*(1-b)) (1/8), and S a b is the node's S; the node's let-bound A, B, C are the radicands a*b, (1-a)*(1-b), A*B, so the radicand of C differs from rnote's only by reassociation.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (g a b : ℝ) (hg0 : 0 < g) (hg1 : g < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (haDegree : ch17Degree 3 g a) (hbDegree : ch17Degree 5 g b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    let C : ℝ := A * B;
    let S : ℝ := Real.sqrt ((1 + Real.sqrt A + Real.sqrt B) / 2);
    S = (((Real.rpow A (1 / 8 : ℝ)) + (Real.rpow B (1 / 8 : ℝ))) - (Real.rpow C (1 / 8 : ℝ))) := by
  have degreeBridge (n : ℕ) (x y : ℝ)
      (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
      (hd : ch17Degree n x y) :
      RNotes.PartI.Chapter17.Degree n x y := by
    have hr : (n : ℝ) * (RNotes.PartI.Chapter17.K (1 - x) /
        RNotes.PartI.Chapter17.K x) =
        RNotes.PartI.Chapter17.K (1 - y) /
          RNotes.PartI.Chapter17.K y := by
      change (n : ℝ) * RNotes.PartI.Chapter17.K (1 - x) /
        RNotes.PartI.Chapter17.K x =
        RNotes.PartI.Chapter17.K (1 - y) /
          RNotes.PartI.Chapter17.K y at hd
      simpa only [mul_div_assoc] using hd
    refine ⟨hx0, hx1, hy0, hy1, ?_⟩
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [mul_div_assoc]
    rw [← hr]
    ring
  have hga : RNotes.PartI.Chapter17.Degree 3 g a :=
    degreeBridge 3 g a hg0 hg1 ha0 ha1 haDegree
  have hgb : RNotes.PartI.Chapter17.Degree 5 g b :=
    degreeBridge 5 g b hg0 hg1 hb0 hb1 hbDegree
  have h := RNotes.PartI.Chapter17.Entry_17_3_15.entry_17_3_15 a b
    ⟨g, hga, hgb⟩
  change Real.sqrt ((1 + Real.sqrt (a * b) +
      Real.sqrt ((1 - a) * (1 - b))) / 2) =
      Real.rpow (a * b) (1 / 8 : ℝ) +
        Real.rpow ((1 - a) * (1 - b)) (1 / 8 : ℝ) -
        Real.rpow (a * b * (1 - a) * (1 - b)) (1 / 8 : ℝ) at h
  rw [show a * b * (1 - a) * (1 - b) =
      (a * b) * ((1 - a) * (1 - b)) by ring] at h
  exact h
