-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_9_1_locations
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:41.001474+00:00
-- url     : https://prove2.me/submissions/8e2d5ea3-0ed8-4e14-bb71-232e0109362a

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_c7.hex_e7.Def_RamanujanLostNotebook_PartI_ch13_ch13PRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Theorems.hex_0c.hex_98.Thm_RamanujanLostNotebook_PartI_theorem_13_9_1_complete
import Definitions.hex_fe.hex_5a.Def_RNotes_P2M_PartI_theorem_13_9_1_locations_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_9_1_locations`

Title: Simple polynomial zeros in parity intervals.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.1, p. 302.
Follows from: `theorem_13_9_1_complete` (the zeros are exactly the selected roots) plus
`theorem_13_9_1_locations_aux` (the polynomial `P` with `P.eval = ch13P`, its `n` simple roots,
and nonzero derivative at each of them).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi0 : 0 < i) (hin : i ≤ n) :
    (∃! x : ℝ, ch13PLo q i < x ∧ x < ch13PHi q i ∧ ch13P (q : ℂ) n (x : ℂ) = 0) ∧
    deriv (ch13P (q : ℂ) n) (ch13PRoot q n i : ℂ) ≠ 0 := by
  constructor
  · refine ⟨ch13PRoot q n i, ?_, ?_⟩
    · exact ⟨(t1391_selected q hq0 hq1 n i hi0 hin).1,
        (t1391_selected q hq0 hq1 n i hi0 hin).2.1,
        (t1391_selected q hq0 hq1 n i hi0 hin).2.2⟩
    · intro y hy
      obtain ⟨i', hi', hin', hy'⟩ :=
        (theorem_13_9_1_complete q hq0 hq1 n (y : ℂ)).mp hy.2.2
      have hyR : y = ch13PRoot q n i' := Complex.ofReal_injective hy'
      have hii' : i' = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hd := t1391_loc_disj q hq0 hq1 n i' i hi' hlt hin
          have h1 : ch13PRoot q n i' < ch13PHi q i := by rw [← hyR]; exact hy.2.1
          have h2 : ch13PLo q i' < ch13PRoot q n i' :=
            (t1391_selected q hq0 hq1 n i' hi' hin').1
          linarith
        · have hd := t1391_loc_disj q hq0 hq1 n i i' hi0 hlt hin'
          have h1 : ch13PLo q i < ch13PRoot q n i' := by rw [← hyR]; exact hy.1
          have h2 : ch13PRoot q n i' < ch13PHi q i' :=
            (t1391_selected q hq0 hq1 n i' hi' hin').2.1
          linarith
      rw [hyR, hii']
  · have h := t1391_loc_deriv_ne q hq0 hq1 n i hi0 hin
    rw [show ch13P (q : ℂ) n = fun z => (t1391_loc_poly q n).eval z from
      funext (fun z => (t1391_loc_eval q n z).symm)]
    rw [Polynomial.deriv]
    exact h
