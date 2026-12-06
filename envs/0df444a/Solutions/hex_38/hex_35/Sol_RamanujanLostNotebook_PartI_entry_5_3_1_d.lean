-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_3_1_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:53:37.329725+00:00
-- url     : https://prove2.me/submissions/17b185b6-2e45-4b1d-8466-c385fc9fff70

import Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A
import Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt
import Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian
import Definitions.hex_5b.hex_c8.Def_RamanujanLostNotebook_PartI_ch05_ch05Tail
import Definitions.hex_3c.hex_4f.Def_RamanujanLostNotebook_PartI_ch05_ch05TailDefined
import Definitions.hex_da.hex_c9.Def_RNotes_PartI_Chapter05_Entry_5_3_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_3_1_d`

Title: Finite fraction with an arbitrary final tail.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.3.1, p. 134, eq. (iv).
Follows from: `RNotes.PartI.Chapter05.Entry_5_3_1.entry_5_3_1_iv` (part (iv) of the entry, also the fourth conjunct of `RNotes.PartI.Chapter05.Entry_5_3_1.entry_5_3_1`); no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: ch05Tail q eta n a and ch05TailDefined q eta n a vs rnote `Entry_5_3_1.cf q η n a` and `Entry_5_3_1.cfDefined q η n a`; same recursions and argument order, differ only in name.
Difference: ch05AInt a q n vs rnote `RNotes.PartI.Chapter05.Entry_5_3_1.Aint q a n` (arguments a, q swapped); same conventions A_(-1)=1, A_(-2)=0 and same finite sum, but the Gaussian coefficient differs in form: platform ch05Gaussian uses [n+1,k+1] = [n,k] + q^(k+1) [n,k+1], rnote uses RNotesQseries.gaussianBinom with [n+1,k+1] = [n,k+1] + q^(n-k) [n,k]. rnote's private lemma `pascal_alt'` in Entry_5_3_1 (from `PartI.Ch03.gaussianBinom_pascal_alt`) gives the platform
recursion for gaussianBinom, so ch05Gaussian = gaussianBinom by induction; no such equality lemma is exported (unchecked).
Difference: argument order (a q eta n h) vs rnote (q η a n h); rnote is over any field, the node over ℂ.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

private theorem ch05Gaussian_eq_rnote_531d (q : ℂ) (n k : ℕ) :
    ch05Gaussian q n k = RNotesQseries.gaussianBinom q n k := by
  induction n generalizing k with
  | zero =>
      cases k <;> rfl
  | succ n ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [ch05Gaussian, ih]
          by_cases hk : k ≤ n
          · rw [RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q n k hk]
            exact add_comm _ _
          · have h0 : n < k := by omega
            have h1 : n < k + 1 := by omega
            have h2 : n + 1 < k + 1 := by omega
            rw [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q h0,
              RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q h1,
              RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q h2]
            simp

private theorem ch05A_eq_rnote_531d (a q : ℂ) (n : ℕ) :
    ch05A a q n = RNotes.PartI.Chapter05.Entry_5_3_1.A q a n := by
  unfold ch05A RNotes.PartI.Chapter05.Entry_5_3_1.A
  simp only [ch05Gaussian_eq_rnote_531d]

private theorem ch05AInt_eq_rnote_531d (a q : ℂ) (n : ℤ) :
    ch05AInt a q n = RNotes.PartI.Chapter05.Entry_5_3_1.Aint q a n := by
  simp only [ch05AInt, RNotes.PartI.Chapter05.Entry_5_3_1.Aint,
    ch05A_eq_rnote_531d]

private theorem ch05Tail_eq_rnote_531d (q eta : ℂ) (n : ℕ) (a : ℂ) :
    ch05Tail q eta n a = RNotes.PartI.Chapter05.Entry_5_3_1.cf q eta n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      simp only [ch05Tail, RNotes.PartI.Chapter05.Entry_5_3_1.cf, ih]

private theorem ch05TailDefined_iff_rnote_531d (q eta : ℂ) (n : ℕ) (a : ℂ) :
    ch05TailDefined q eta n a ↔
      RNotes.PartI.Chapter05.Entry_5_3_1.cfDefined q eta n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      simp only [ch05TailDefined, RNotes.PartI.Chapter05.Entry_5_3_1.cfDefined,
        ih, ch05Tail_eq_rnote_531d]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a q eta : ℂ) (n : ℕ) (h : ch05TailDefined q eta n a) :
    ch05AInt a q (n : ℤ) + eta * ch05AInt a q ((n : ℤ) - 1) ≠ 0 ∧
    ch05Tail q eta n a =
      (ch05AInt (a * q) q ((n : ℤ) - 1) + eta * ch05AInt (a * q) q ((n : ℤ) - 2)) /
        (ch05AInt a q (n : ℤ) + eta * ch05AInt a q ((n : ℤ) - 1)) := by
  have hd : RNotes.PartI.Chapter05.Entry_5_3_1.cfDefined q eta n a :=
    (ch05TailDefined_iff_rnote_531d q eta n a).mp h
  simpa only [ch05AInt_eq_rnote_531d, ch05Tail_eq_rnote_531d] using
    (RNotes.PartI.Chapter05.Entry_5_3_1.entry_5_3_1_iv q eta a n hd)
