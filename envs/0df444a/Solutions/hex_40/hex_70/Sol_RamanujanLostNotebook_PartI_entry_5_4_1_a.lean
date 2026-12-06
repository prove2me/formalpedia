-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_4_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:22:35.113255+00:00
-- url     : https://prove2.me/submissions/1b6edb91-97f7-42f9-ab91-429d4213ca52

import Definitions.hex_be.hex_25.Def_RamanujanLostNotebook_PartI_ch05_ch05K
import Definitions.hex_be.hex_3a.Def_RamanujanLostNotebook_PartI_ch05_ch05T
import Definitions.hex_e6.hex_2e.Def_RNotes_PartI_Chapter05_Entry_5_4_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_4_1_a`

Title: Singular modulus 47 gives a finite-fraction zero.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.4.1, p. 138, eq. (5.4.4).
Follows from: `RNotes.PartI.Chapter05.Entry_5_4_1.entry_5_4_1_cf` (equation (5.4.4)), with `RNotes.PartI.Chapter05.Entry_5_4_1.t_eqn` (t^5 + 2t^4 + 2t^3 + t^2 - 1 = 0) and `RNotes.PartI.Chapter05.Entry_5_4_1.t_pos`; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: hypotheses 0 < k, k < 1, ch05K (√(1-k^2)) / ch05K k = √47 vs rnote `RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 47 k` (the same three facts; ch05K and ClassInvariantDefs.completeEllipticK have the same integrand, ClassInvariantDefs.compl k = √(1-k^2)).
Difference: ch05T k (written with Real.rpow) vs rnote `Entry_5_4_1.t k` = 2^(1/3) (k · compl k)^(1/12); same formula up to unfolding.
Difference: extra conjuncts 1 - t^4 ≠ 0, 1 - t^3/(1 - t^4) ≠ 0, 1 - t^2/(1 - t^3/(1 - t^4)) ≠ 0; not in rnote, to be derived from t_eqn and t_pos (unchecked).
Difference: rnote's innermost term is t^4/1, the node's is t^4 (div_one).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hK : ch05K (Real.sqrt (1 - k ^ 2)) / ch05K k = Real.sqrt 47) :
    let t := ch05T k
    1 - t ^ 4 ≠ 0 ∧ 1 - t ^ 3 / (1 - t ^ 4) ≠ 0 ∧
      1 - t ^ 2 / (1 - t ^ 3 / (1 - t ^ 4)) ≠ 0 ∧
      1 - t / (1 - t ^ 2 / (1 - t ^ 3 / (1 - t ^ 4))) = 0 := by
  have hk : RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 47 k := by
    refine ⟨hk0, hk1, ?_⟩
    simpa only [RNotes.PartI.Chapter05.ClassInvariantDefs.compl,
      RNotes.PartI.Chapter05.ClassInvariantDefs.completeEllipticK, ch05K] using hK
  let u := ch05T k
  have ht : u = RNotes.PartI.Chapter05.Entry_5_4_1.t k := rfl
  have hu : 0 < u := by
    rw [ht]
    exact RNotes.PartI.Chapter05.Entry_5_4_1.t_pos k hk
  have hp : u ^ 5 + 2 * u ^ 4 + 2 * u ^ 3 + u ^ 2 - 1 = 0 := by
    rw [ht]
    exact RNotes.PartI.Chapter05.Entry_5_4_1.t_eqn k hk
  have h4 : 0 < 1 - u ^ 4 := by
    nlinarith [pow_pos hu 5, pow_pos hu 4, pow_pos hu 3, pow_pos hu 2]
  have h34 : 0 < 1 - u ^ 4 - u ^ 3 := by
    nlinarith [pow_pos hu 5, pow_pos hu 4, pow_pos hu 3, pow_pos hu 2]
  have h3eq : 1 - u ^ 3 / (1 - u ^ 4) =
      (1 - u ^ 4 - u ^ 3) / (1 - u ^ 4) := by
    field_simp [h4.ne'] <;> ring
  have h3 : 1 - u ^ 3 / (1 - u ^ 4) ≠ 0 := by
    rw [h3eq]
    exact div_ne_zero h34.ne' h4.ne'
  have hcf : 1 - u / (1 - u ^ 2 / (1 - u ^ 3 / (1 - u ^ 4))) = 0 := by
    rw [ht]
    simpa only [div_one] using
      (RNotes.PartI.Chapter05.Entry_5_4_1.entry_5_4_1_cf k hk)
  have h2 : 1 - u ^ 2 / (1 - u ^ 3 / (1 - u ^ 4)) ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hcf
    norm_num at hcf
  exact ⟨h4.ne', h3, h2, hcf⟩
