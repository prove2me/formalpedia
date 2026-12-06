-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_20
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:25:22.268582+00:00
-- url     : https://prove2.me/submissions/eac5f6ef-5bd6-4950-b83d-e23f85538d79

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_e6.hex_e3.Def_RNotes_PartI_Chapter17_Entry_17_3_20
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_20`

Title: Degree-71 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.20, p. 390.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_20.entry_17_3_20` (module `RNotes.PartI.Chapter17.Entry_17_3_20`), which proves statement `RNotes.PartI.Chapter17.e17320` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: notation. rnote's A a b, B a b, C a b are the eighth roots rp (a*b) (1/8), rp ((1-a)*(1-b)) (1/8), rp (a*b*(1-a)*(1-b)) (1/8), and S a b is the node's S; the node's let-bound A, B, C are the radicands a*b, (1-a)*(1-b), A*B, so the radicand of C differs from rnote's only by reassociation.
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
    S = ((((((1 + (Real.rpow A (1 / 4 : ℝ))) + (Real.rpow B (1 / 4 : ℝ))) - (Real.rpow A (1 / 8 : ℝ))) - (Real.rpow B (1 / 8 : ℝ))) + (Real.rpow C (1 / 8 : ℝ))) + (((Real.rpow 2 (2 / 3 : ℝ)) * (Real.rpow C (1 / 24 : ℝ))) * (((Real.rpow A (1 / 8 : ℝ)) + (Real.rpow B (1 / 8 : ℝ))) - 1))) := by
  have hK (x : ℝ) : ch17K x = RNotes.PartI.Chapter17.K x := rfl
  have hratio :
      (71 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
        RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    simpa only [ch17Degree, hK, Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hd : RNotes.PartI.Chapter17.Degree 71 a b := by
    refine ⟨ha0, ha1, hb0, hb1, ?_⟩
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc, ← hratio] <;> ring
  have h := RNotes.PartI.Chapter17.Entry_17_3_20.entry_17_3_20 a b
  unfold RNotes.PartI.Chapter17.e17320 at h
  simpa only [RNotes.PartI.Chapter17.S, RNotes.PartI.Chapter17.A,
    RNotes.PartI.Chapter17.B, RNotes.PartI.Chapter17.C,
    RNotes.PartI.Chapter17.rp, mul_assoc] using h hd
