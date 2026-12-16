-- Prove2me | Definitions.hex_d2.hex_49.Def_RNotes_P2M_PartII_entry_3_3_3_aux
-- name    : RNotes_P2M_PartII_entry_3_3_3_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:38:22.505837+00:00
-- url     : https://prove2.me/theorems/d249446a-ffb2-54d8-a270-482e216229bf
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_3_3_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_3_3_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_3_3_aux of the rnote repository at ff7e780a.

import Definitions.hex_d0.hex_77.Def_RamanujanLostNotebook_PartII_ch03_ch03F
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_73.hex_c4.Def_RNotes_PartII_Chapter03_Entry_3_3_3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_3_3`.

The node's identity is `RNotes.PartII.Chapter03.Entry_3_3_3.statement` (the
conclusion of `correctedIdentity` on `correctedDomain`), with rnote's parameter
`n` instantiated at the node's `u`.  The three bilateral summability
obligations come from `F_eq_theta` and `thetaSummable_of_norm_mul_lt_one`; the
Lambert-tail summability from the two specialized `1ψ1` halves of Entry 3.3.2;
and `DenominatorAdmissible` from the node's finiteness hypothesis.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- `ch03F` is rnote's auxiliary bilateral function `F`. -/
lemma ch03F_eq_F (x y : ℂ) :
    ch03F x y = RNotes.PartII.Chapter03.Entry_3_3_3.F x y := rfl

/-- `eulerFunction q` is the platform infinite q-Pochhammer symbol at `(q,q)`. -/
lemma eulerFunction_eq_qPochInf (q : ℂ) :
    RNotes.eulerFunction q = qPochInf q q := by
  rw [RNotes.eulerFunction, qPochInf_eq_qPochhammerInfinity]

/-- Summability of a bilateral theta series `∑ z, r^(z^2) y^z`. -/
lemma summable_theta_333 (r y : ℂ) (hr : r ≠ 0) (hy : y ≠ 0)
    (h2 : ‖r ^ 2‖ < 1) :
    Summable (fun z : ℤ => r ^ (z ^ 2) * y ^ z) := by
  have hmul : r * y * (r / y) = r ^ 2 := by
    field_simp [hy]
  have h := RNotes.thetaSummable_of_norm_mul_lt_one (r * y) (r / y)
    (by rw [hmul]; exact h2)
  refine (summable_congr ?_).mpr h
  intro z
  change RNotes.PartII.Chapter03.Entry_3_3_3.FTerm r y z =
    RNotes.ramanujanThetaTerm (r * y) (r / y) z
  exact RNotes.PartII.Chapter03.Entry_3_3_3.FTerm_eq_thetaTerm r y hr hy z

/-- The node's finiteness hypothesis gives `DenominatorAdmissible`. -/
lemma denominatorAdmissible_333 (a b u : ℂ) (hu : u ≠ 0)
    (hfin : ∀ n : ℕ, u + (a * b) ^ (n + 1) ≠ 0 ∧
      1 + u * (a * b) ^ (n + 1) ≠ 0) :
    RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u := by
  constructor
  · apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    have hfac : RNotes.qPochhammerFactor (-(a * b) / u) (a * b) k =
        (u + (a * b) ^ (k + 1)) / u := by
      rw [RNotes.qPochhammerFactor, pow_succ]
      field_simp [hu]
      ring
    rw [hfac]
    exact div_ne_zero (hfin k).1 hu
  · apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    have hfac : RNotes.qPochhammerFactor (-(u * (a * b))) (a * b) k =
        1 + u * (a * b) ^ (k + 1) := by
      rw [RNotes.qPochhammerFactor, pow_succ]
      ring
    rw [hfac]
    exact (hfin k).2

/-- The first Lambert tail is summable. -/
lemma firstTerm_summable_333 (a b u : ℂ)
    (h : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u)
    (hden : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u)
    (hu1 : u + 1 ≠ 0) :
    Summable (fun n : ℕ => RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u n) := by
  have hs := RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm_summable
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDomain h)
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDenominators h hden)
  have hsTail : Summable (fun j : ℕ =>
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm
        (-1 / u) (-(a * b) / u) (a * b) a (j + 1)) :=
    (summable_nat_add_iff 1).2 hs
  have hfun : (fun j : ℕ =>
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm
        (-1 / u) (-(a * b) / u) (a * b) a (j + 1)) =
      fun j : ℕ => (u + 1) *
        RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u j := by
    funext j
    exact RNotes.PartII.Chapter03.Entry_3_3_2.positiveTerm_succ_specialization h hden j
  rw [hfun] at hsTail
  exact (summable_mul_left_iff hu1).mp hsTail

/-- The second Lambert tail is summable. -/
lemma secondTerm_summable_333 (a b u : ℂ)
    (h : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u)
    (hden : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u)
    (hu1 : u + 1 ≠ 0) :
    Summable (fun n : ℕ => RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u n) := by
  have hs := RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm_summable
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDomain h)
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDenominators h hden)
  have hfun : (fun j : ℕ =>
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm
        (-1 / u) (-(a * b) / u) (a * b) a j) =
      fun j : ℕ => (u + 1) *
        RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u j := by
    funext j
    exact RNotes.PartII.Chapter03.Entry_3_3_2.negativeTerm_specialization h hden j
  have hs' : Summable (fun j : ℕ =>
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm
        (-1 / u) (-(a * b) / u) (a * b) a j) := hs
  rw [hfun] at hs'
  exact (summable_mul_left_iff hu1).mp hs'

/-- The Entry 3.3.3 identity. -/
lemma identity_333 (a b u r : ℂ)
    (h : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u)
    (hden : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u)
    (hu1 : u + 1 ≠ 0) (hr : r ^ 2 = a * b) :
    (ch03F r (u * (b / r)) * qPochInf (a * b) (a * b) ^ 3) /
        (u * ch03F r (-(b / r)) * ch03F r (u * r)) =
      1 / (u + 1) + ∑' n : ℕ,
        (RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u n +
         RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u n) := by
  have hcorr := RNotes.PartII.Chapter03.Entry_3_3_3.correctedIdentity a b u r ⟨h, hu1⟩ hden hr
  unfold RNotes.PartII.Chapter03.Entry_3_3_3.statement at hcorr
  have hnum : RNotes.PartII.Chapter03.Entry_3_3_3.thetaNumerator a b u r =
      ch03F r (u * (b / r)) * qPochInf (a * b) (a * b) ^ 3 := by
    rw [RNotes.PartII.Chapter03.Entry_3_3_3.thetaNumerator, eulerFunction_eq_qPochInf]
    rfl
  have hden' : RNotes.PartII.Chapter03.Entry_3_3_3.thetaDenominator b u r =
      u * ch03F r (-(b / r)) * ch03F r (u * r) := by
    rw [RNotes.PartII.Chapter03.Entry_3_3_3.thetaDenominator]
    rfl
  have hf := firstTerm_summable_333 a b u h hden hu1
  have hg := secondTerm_summable_333 a b u h hden hu1
  have hseries : (1 : ℂ) / (u + 1) +
      RNotes.PartII.Chapter03.Entry_3_3_2.firstSeries a b u +
      RNotes.PartII.Chapter03.Entry_3_3_2.secondSeries a b u =
      (1 : ℂ) / (u + 1) + ∑' n : ℕ,
        (RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u n +
         RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u n) := by
    rw [RNotes.PartII.Chapter03.Entry_3_3_2.firstSeries,
      RNotes.PartII.Chapter03.Entry_3_3_2.secondSeries]
    rw [add_assoc]
    rw [← hf.tsum_add hg]
  rw [hnum, hden', hseries] at hcorr
  exact hcorr

end

end RamanujanLostNotebook.PartII


