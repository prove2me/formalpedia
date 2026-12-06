-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:23:41.9331+00:00
-- url     : https://prove2.me/submissions/7ac04dbc-0982-4920-9a31-fcc3a052bdbe

import Definitions.hex_be.hex_25.Def_RamanujanLostNotebook_PartI_ch05_ch05K
import Definitions.hex_be.hex_3a.Def_RamanujanLostNotebook_PartI_ch05_ch05T
import Definitions.hex_6e.hex_ae.Def_RNotes_PartI_Chapter05_Entry_5_4_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_4_3`

Title: Singular modulus 23 gives a finite-fraction zero.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.4.3, p. 139, eq. (5.4.16).
Follows from: `RNotes.PartI.Chapter05.Entry_5_4_3.entry_5_4_3`, with `RNotes.PartI.Chapter05.Entry_5_4_3.t_eqn` (t^3 + t^2 - 1 = 0) and `RNotes.PartI.Chapter05.Entry_5_4_3.t_pos`; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: hypotheses 0 < k, k < 1, ch05K (√(1-k^2)) / ch05K k = √23 vs rnote `RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 23 k` (the same three facts; ch05K and ClassInvariantDefs.completeEllipticK have the same integrand, ClassInvariantDefs.compl k = √(1-k^2)).
Difference: ch05T k (written with Real.rpow) vs rnote `Entry_5_4_3.t k` = 2^(1/3) (k · compl k)^(1/12); same formula up to unfolding.
Difference: extra conjunct 1 - t^3 ≠ 0; not in rnote, from t_eqn (1 - t^3 = t^2) and t_pos.
Difference: rnote's innermost term is t^3/1, the node's is t^3 (div_one).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hK : ch05K (Real.sqrt (1 - k ^ 2)) / ch05K k = Real.sqrt 23) :
    let t := ch05T k
    1 - t ^ 3 ≠ 0 ∧
      1 - t ^ 2 / (1 - t ^ 3) = 0 := by
  have hk : RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 23 k :=
    ⟨hk0, hk1, hK⟩
  let u : ℝ := RNotes.PartI.Chapter05.Entry_5_4_3.t k
  change 1 - u ^ 3 ≠ 0 ∧ 1 - u ^ 2 / (1 - u ^ 3) = 0
  have hp : 0 < u := RNotes.PartI.Chapter05.Entry_5_4_3.t_pos k hk
  have he : u ^ 3 + u ^ 2 - 1 = 0 :=
    RNotes.PartI.Chapter05.Entry_5_4_3.t_eqn k hk
  have hd : 1 - u ^ 3 = u ^ 2 := by linarith only [he]
  have hne : u ^ 2 ≠ 0 := (pow_pos hp 2).ne'
  rw [hd]
  exact ⟨hne, by rw [div_self hne, sub_self]⟩
