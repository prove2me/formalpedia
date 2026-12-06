-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_8_5_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:57:07.188816+00:00
-- url     : https://prove2.me/submissions/598b0f48-b3e1-477c-8fb7-a41c8d2d0111

import Definitions.hex_95.hex_fc.Def_RamanujanLostNotebook_PartI_ch08_ch08C0
import Definitions.hex_90.hex_8e.Def_RamanujanLostNotebook_PartI_ch08_ch08C1
import Definitions.hex_d7.hex_15.Def_RamanujanLostNotebook_PartI_ch08_ch08C2
import Definitions.hex_2d.hex_86.Def_RamanujanLostNotebook_PartI_ch08_ch08Prefix
import Definitions.hex_7f.hex_90.Def_RNotes_PartI_Chapter08_Entry_8_5_1
import Definitions.hex_0d.hex_90.Def_RNotes_PartI_Chapter08_Entry_8_5_1_Part02Aux
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_8_5_1_b`

Title: Three-term asymptotics for a difference-equation solution family.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.5.1, p. 214, eq. (8.5.2); (8.5.3).
Follows from: `RNotes.PartI.Chapter08.Entry_8_5_1_Proof.entry_8_5_1_part02` (equal to `RNotes.PartI.Chapter08.Entry_8_5_1_Part02Aux.part02`), proving the statement def `RNotes.PartI.Chapter08.Entry_8_5_1.part02LiteralStatement`, which uses `RNotes.PartI.Chapter08.Entry_8_5_1.RecurrenceSolution` and `printedPrefix`. The imported module `RNotes.PartI.Chapter08.Entry_8_5_1` holds only the statement; import `RNotes.PartI.Chapter08.Entry_8_5_1_Proof` or `Entry_8_5_1_Part02Aux`.
Difference: none visible beyond unfolding. `ch08Prefix lambda phi x` = ch08C0 + x ch08C1 + x^2 ch08C2 has the same terms as rnote's `printedPrefix` (constant 1 - phi 0 / (1 - lambda phi 0), `linearCoefficient`, `quadraticCoefficient`, in the corrected form with phi 1 and phi 2 inside the fractions); the node writes `RecurrenceSolution` inline and `Asymptotics.IsLittleO` for `=o[nhds 0]`. Definitional equality is expected but unchecked.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (phi : ℕ → ℝ) :
    ∃ U : ℝ → ℝ → ℝ,
      (∀ lambda : ℝ, 1 - lambda * phi 0 ≠ 0 →
        1 - (lambda - 1) * phi 0 ≠ 0 →
        ∀ᶠ x : ℝ in nhds 0,
          U (lambda - 1) x ≠ 0 ∧
          U lambda x + 1 / U (lambda - 1) x = 1 + Real.exp (lambda * x)) ∧
      (∀ lambda : ℝ, 1 - lambda * phi 0 ≠ 0 →
        Asymptotics.IsLittleO (nhds 0)
          (fun x : ℝ => U lambda x - ch08Prefix lambda phi x) (fun x : ℝ => x ^ 2)) := by
  have h := RNotes.PartI.Chapter08.Entry_8_5_1_Part02Aux.part02
  unfold RNotes.PartI.Chapter08.Entry_8_5_1.part02LiteralStatement at h
  obtain ⟨U, hrec, hasym⟩ := h phi
  refine ⟨U, ?_, ?_⟩
  · exact hrec
  · intro lambda hl
    have hp : ch08Prefix lambda phi =
        RNotes.PartI.Chapter08.Entry_8_5_1.printedPrefix lambda phi := by
      rfl
    rw [hp]
    exact hasym lambda hl
