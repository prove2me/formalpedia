-- Prove2me | Definitions.hex_72.hex_0a.Def_RNotes_P2M_PartII_entry_3_6_5_aux
-- name    : RNotes_P2M_PartII_entry_3_6_5_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:11.077849+00:00
-- url     : https://prove2.me/theorems/720a5f69-66f3-5650-9a51-a492b4b89082
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_6_5_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_6_5_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_6_5_aux of the rnote repository at ff7e780a.

import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_eb.Def_RNotes_PartII_Chapter03_Entry_3_6_5
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_6_5`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_6_5.literalCorrectedStatement`, obtained from
`correctedIdentity` via `correctedStatement_iff_literalCorrectedStatement`
(needs `q ≠ 0`).  The node sums over `Finset.range (2*k)` while rnote sums
over `Fin (2*k)`; the two agree by `Fin.sum_univ_eq_sum_range`, and the
summands agree by the definitions of `thetaExponent` and `lambertExponent`.
The summability conjuncts are `thetaTerm_summable` and `lambertTerm_summable`.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The node's theta summand, indexed by a natural number. -/
def nodeThetaSum_365 (q : ℂ) (k : ℕ) (j : ℕ) : ℂ :=
  ∑' z : ℤ, q ^ ((k:ℤ)*z^2 + (j:ℤ)*z)

/-- The node's Lambert summand, indexed by a natural number. -/
def nodeLambertSum_365 (q : ℂ) (k : ℕ) (j : ℕ) : ℂ :=
  ∑' z : ℤ, q ^ (((2*(k:ℤ)*z+(j:ℤ))*(2*(k:ℤ)*z+(j:ℤ)+1))/2-(k:ℤ)*z^2-(j:ℤ)*z) /
    (1 + q ^ (2*(k:ℤ)*z+(j:ℤ)))

/-- The node's residue summand, indexed by a natural number. -/
def nodeSummand_365 (q : ℂ) (k : ℕ) (j : ℕ) : ℂ :=
  (-1:ℂ)^j * nodeThetaSum_365 q k j * nodeLambertSum_365 q k j

/-- The node's theta summand agrees with rnote's `thetaSeries`. -/
lemma nodeThetaSum_eq_365 (q : ℂ) (k : ℕ) (j : Fin (2*k)) :
    nodeThetaSum_365 q k j.1 =
      RNotes.PartII.Chapter03.Entry_3_6_5.thetaSeries q k j := by
  rw [nodeThetaSum_365, RNotes.PartII.Chapter03.Entry_3_6_5.thetaSeries]
  apply tsum_congr
  intro z
  simp [RNotes.PartII.Chapter03.Entry_3_6_5.thetaTerm,
    RNotes.PartII.Chapter03.Entry_3_6_5.thetaExponent,
    RNotes.PartII.Chapter03.Entry_3_6_5.residueVal]

/-- The node's Lambert summand agrees with rnote's `lambertSeries`. -/
lemma nodeLambertSum_eq_365 (q : ℂ) (k : ℕ) (j : Fin (2*k)) :
    nodeLambertSum_365 q k j.1 =
      RNotes.PartII.Chapter03.Entry_3_6_5.lambertSeries q k j := by
  rw [nodeLambertSum_365, RNotes.PartII.Chapter03.Entry_3_6_5.lambertSeries]
  apply tsum_congr
  intro z
  simp [RNotes.PartII.Chapter03.Entry_3_6_5.lambertTerm,
    RNotes.PartII.Chapter03.Entry_3_6_5.lambertExponent,
    RNotes.PartII.Chapter03.Entry_3_6_5.residueIndex,
    RNotes.PartII.Chapter03.Entry_3_6_5.residueVal,
    RNotes.thetaForwardInteger]

/-- Summability of the node's theta series. -/
lemma theta_summable_365 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j < 2*k) :
    Summable (fun z : ℤ => q ^ ((k:ℤ)*z^2 + (j:ℤ)*z)) := by
  let j' : Fin (2*k) := ⟨j, hj⟩
  have h := RNotes.PartII.Chapter03.Entry_3_6_5.thetaTerm_summable q k hq hq0 hk j'
  refine (summable_congr ?_).mp h
  intro z
  simp [RNotes.PartII.Chapter03.Entry_3_6_5.thetaTerm,
    RNotes.PartII.Chapter03.Entry_3_6_5.thetaExponent,
    RNotes.PartII.Chapter03.Entry_3_6_5.residueVal, j']

/-- Summability of the node's Lambert series. -/
lemma lambert_summable_365 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j < 2*k) :
    Summable (fun z : ℤ => q ^ (((2*(k:ℤ)*z+(j:ℤ))*(2*(k:ℤ)*z+(j:ℤ)+1))/2-(k:ℤ)*z^2-(j:ℤ)*z) /
      (1 + q ^ (2*(k:ℤ)*z+(j:ℤ)))) := by
  let j' : Fin (2*k) := ⟨j, hj⟩
  have h := RNotes.PartII.Chapter03.Entry_3_6_5.lambertTerm_summable q k hq hq0 hk j'
  refine (summable_congr ?_).mp h
  intro z
  simp [RNotes.PartII.Chapter03.Entry_3_6_5.lambertTerm,
    RNotes.PartII.Chapter03.Entry_3_6_5.lambertExponent,
    RNotes.PartII.Chapter03.Entry_3_6_5.residueIndex,
    RNotes.PartII.Chapter03.Entry_3_6_5.residueVal,
    RNotes.thetaForwardInteger, j']

/-- The summability conjunct. -/
lemma summable_365 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∀ j ∈ Finset.range (2 * k),
      Summable (fun z : ℤ => q ^ ((k:ℤ)*z^2 + (j:ℤ)*z)) ∧
      Summable (fun z : ℤ => q ^ (((2*(k:ℤ)*z+(j:ℤ))*(2*(k:ℤ)*z+(j:ℤ)+1))/2-(k:ℤ)*z^2-(j:ℤ)*z) /
        (1 + q ^ (2*(k:ℤ)*z+(j:ℤ)))) := by
  intro j hj
  have hj' : j < 2 * k := by simpa using hj
  exact ⟨theta_summable_365 q hq hq0 k hk j hj',
    lambert_summable_365 q hq hq0 k hk j hj'⟩

/-- The Entry 3.6.5 identity. -/
lemma identity_365 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) (hk : 0 < k) :
    (2 : ℂ) * (∑ j ∈ Finset.range (2 * k), nodeSummand_365 q k j) =
      (thetaPhi (-q)) ^ 2 * thetaPhi (-(q^k)) := by
  have h := (RNotes.PartII.Chapter03.Entry_3_6_5.correctedStatement_iff_literalCorrectedStatement
      q k hq hq0 hk).mp
    (RNotes.PartII.Chapter03.Entry_3_6_5.correctedIdentity q k hq hk)
  have hsum : (∑ j ∈ Finset.range (2*k), nodeSummand_365 q k j) =
      RNotes.PartII.Chapter03.Entry_3_6_5.printedResidueSum q k := by
    rw [RNotes.PartII.Chapter03.Entry_3_6_5.printedResidueSum,
      ← Fin.sum_univ_eq_sum_range (nodeSummand_365 q k) (2*k)]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [nodeSummand_365,
      RNotes.PartII.Chapter03.Entry_3_6_5.printedResidueTerm]
    rw [nodeThetaSum_eq_365, nodeLambertSum_eq_365]
  have hphi1 : RNotes.PartII.Chapter03.Entry_3_6_4.phi (-q) = thetaPhi (-q) := by
    rw [thetaPhi_eq_ramanujanTheta]; rfl
  have hphi2 : RNotes.PartII.Chapter03.Entry_3_6_4.phi (-(q^k)) =
      thetaPhi (-(q^k)) := by
    rw [thetaPhi_eq_ramanujanTheta]; rfl
  rw [hsum, ← hphi1, ← hphi2, ← RNotes.PartII.Chapter03.Entry_3_6_5.sourceRhs]
  exact h

end

end RamanujanLostNotebook.PartII


