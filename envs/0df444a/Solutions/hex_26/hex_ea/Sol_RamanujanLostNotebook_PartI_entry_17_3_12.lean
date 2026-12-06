-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_12
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:20:03.36623+00:00
-- url     : https://prove2.me/submissions/50d60662-87b2-4170-8d12-9c8c12f41212

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_30.hex_2f.Def_RNotes_PartI_Chapter17_Entry_17_3_12
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_12`

Title: Degree-15 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.12, p. 387.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_12.entry_17_3_12` (module `RNotes.PartI.Chapter17.Entry_17_3_12`), which proves statement `RNotes.PartI.Chapter17.e17312` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: rnote writes rp x r, a definitional alias of Real.rpow x r. The node's A, B are the radicands a*b and (1-a)*(1-b); the equation is otherwise the same.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 15 a b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    (((Real.rpow A (1 / 16 : ℝ)) * ((Real.rpow ((1 + (Real.sqrt a)) * (1 + (Real.sqrt b))) (1 / 4 : ℝ)) + (Real.rpow ((1 - (Real.sqrt a)) * (1 - (Real.sqrt b))) (1 / 4 : ℝ)))) + ((Real.rpow B (1 / 16 : ℝ)) * ((Real.rpow ((1 + (Real.sqrt (1 - a))) * (1 + (Real.sqrt (1 - b)))) (1 / 4 : ℝ)) + (Real.rpow ((1 - (Real.sqrt (1 - a))) * (1 - (Real.sqrt (1 - b)))) (1 / 4 : ℝ))))) = (Real.sqrt 2) := by
  have hratio :
      (15 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
        RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    simpa only [ch17Degree, ch17K, RNotes.PartI.Chapter17.K,
      Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hd : RNotes.PartI.Chapter17.Degree 15 a b := by
    refine ⟨ha0, ha1, hb0, hb1, ?_⟩
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc, ← hratio] <;> ring
  have h := RNotes.PartI.Chapter17.Entry_17_3_12.entry_17_3_12 a b
  unfold RNotes.PartI.Chapter17.e17312 at h
  simpa only [RNotes.PartI.Chapter17.rp] using h hd
