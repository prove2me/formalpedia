-- Prove2me | Definitions.hex_3c.hex_30.Def_RNotes_PartII_Chapter04_Entry_4_2_9
-- name    : RNotes_PartII_Chapter04_Entry_4_2_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:15:40.718193+00:00
-- url     : https://prove2.me/theorems/3c30e77d-aee3-5ab6-8d05-25b319c66e76
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_9
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_9 of the rnote repository at ff7e780a.

import Definitions.hex_7d.hex_d3.Def_RNotes_PartII_Chapter04_Entry_4_2_8

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.9

The source reduces this entry to Entry 4.2.8 through an elementary alternating
recurrence in an auxiliary shift `r`.  Its displayed calculation suppresses
the generally nonzero zeroth term and then reintroduces the same endpoint
during the next index shift.  The proof below separates that endpoint before shifting,
so every intermediate equality is literal.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_9

open RNotes
open Filter Topology
open scoped BigOperators

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def shiftedTerm
    (c q : ℂ) (r s n : ℕ) : ℂ :=
  Upstream.finiteQPoch c q n * q ^ ((n + r) ^ 2) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch q (q ^ 2) (n + r + s))

noncomputable def firstTerm (q : ℂ) (r n : ℕ) : ℂ :=
  shiftedTerm (-1) q r 0 n

noncomputable def secondTerm (q : ℂ) (r n : ℕ) : ℂ :=
  shiftedTerm (-q) q r 1 n

noncomputable def auxiliary (q : ℂ) (r : ℕ) : ℂ :=
  (∑' n : ℕ, firstTerm q r n) - ∑' n : ℕ, secondTerm q r n

noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch q (q ^ 2) (n + 1))

noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

noncomputable def statement (q : ℂ) : Prop :=
  Chapter01.Entry_1_4_9.phiNeg (q ^ 3) /
      Chapter01.Entry_1_4_9.phiNeg q =
    rightSeries q

private theorem quadratic_eq_thetaNatTerm (q : ℂ) (n : ℕ) :
    q ^ (n ^ 2) = thetaNatTerm q (q ^ 2) n := by
  unfold thetaNatTerm
  rw [show (q ^ 2) ^ Nat.choose n 2 =
      q ^ (2 * Nat.choose n 2) by rw [← pow_mul], ← pow_add]
  congr 1
  have h := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  omega

/-! ## Uniform control of the shifted auxiliary series -/

theorem exists_shiftedTerm_norm_bound
    (c q : ℂ) (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s n : ℕ,
      ‖shiftedTerm c q r s n‖ ≤
        C * ‖thetaNatTerm q (q ^ 2) n‖ := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    Chapter01.Heine.norm_sq_lt_one q hq
  obtain ⟨C₀, hC₀⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound c q hq
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hqInf
  have hoddInf : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q (q ^ 2) hq2 hoddInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch c q 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)⁻¹).trans (hC₂ 0)
  refine ⟨C₀ * C₁ * C₂, mul_nonneg (mul_nonneg hC₀0 hC₁0) hC₂0, ?_⟩
  intro r s n
  have hexponent : n ^ 2 ≤ (n + r) ^ 2 := by
    exact Nat.pow_le_pow_left (Nat.le_add_right n r) 2
  have hpower : ‖q ^ ((n + r) ^ 2)‖ ≤ ‖thetaNatTerm q (q ^ 2) n‖ := by
    rw [← quadratic_eq_thetaNatTerm q n]
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexponent
  rw [shiftedTerm, div_eq_mul_inv, mul_inv_rev,
    norm_mul, norm_mul, norm_mul]
  calc
    ‖Upstream.finiteQPoch c q n‖ * ‖q ^ ((n + r) ^ 2)‖ *
          (‖(Upstream.finiteQPoch q (q ^ 2) (n + r + s))⁻¹‖ *
            ‖(Upstream.finiteQPoch q q n)⁻¹‖) ≤
        ‖Upstream.finiteQPoch c q n‖ *
          ‖thetaNatTerm q (q ^ 2) n‖ *
          (‖(Upstream.finiteQPoch q (q ^ 2) (n + r + s))⁻¹‖ *
            ‖(Upstream.finiteQPoch q q n)⁻¹‖) := by gcongr
    _ = (‖Upstream.finiteQPoch c q n‖ *
          ‖(Upstream.finiteQPoch q q n)⁻¹‖ *
          ‖(Upstream.finiteQPoch q (q ^ 2) (n + r + s))⁻¹‖) *
            ‖thetaNatTerm q (q ^ 2) n‖ := by ring
    _ ≤ (C₀ * C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) n‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul (hC₀ n) (hC₁ n) (norm_nonneg _) hC₀0)
          (hC₂ (n + r + s)) (norm_nonneg _)
          (mul_nonneg hC₀0 hC₁0))
        (norm_nonneg _)

theorem shiftedTerm_summable
    (c q : ℂ) (hq : chapterDomain q) (r s : ℕ) :
    Summable (shiftedTerm c q r s) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    Chapter01.Heine.norm_sq_lt_one q hq
  obtain ⟨C, _hC0, hC⟩ := exists_shiftedTerm_norm_bound c q hq
  exact ((summable_thetaNatTerm q (q ^ 2) hq2).norm.mul_left C).of_norm_bounded
    (fun n => hC r s n)

theorem shiftedTerm_tendsto_zero
    (c q : ℂ) (hq : chapterDomain q) (s n : ℕ) :
    Tendsto (fun r : ℕ => shiftedTerm c q r s n) atTop (nhds 0) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    Chapter01.Heine.norm_sq_lt_one q hq
  have hpower : Tendsto (fun r : ℕ => q ^ ((n + r) ^ 2)) atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun r : ℕ => ‖q‖ ^ r)
    · intro r
      rw [norm_pow]
      apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
      have hr : r ≤ n + r := Nat.le_add_left r n
      by_cases hnr : n + r = 0
      · omega
      · exact hr.trans (by
          simpa [pow_two] using
            Nat.le_mul_of_pos_right (n + r) (Nat.pos_of_ne_zero hnr))
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hodd := (tendsto_finiteQPoch_atTop q (q ^ 2) hq2).comp
    (tendsto_add_atTop_nat (n + s))
  have hodd' : Tendsto
      (fun r : ℕ => Upstream.finiteQPoch q (q ^ 2) (n + r + s))
      atTop (nhds (qPochhammerInfinity q (q ^ 2))) := by
    first | (have hsimpa_aux := hodd; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hodd; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hodd
          | (convert hodd using 2 <;> first | rfl | (funext n; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]) | simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
          | simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hodd
  have hfinite : Upstream.finiteQPoch q q n ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq n
  have hoddInf : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hnum : Tendsto
      (fun r : ℕ => Upstream.finiteQPoch c q n * q ^ ((n + r) ^ 2))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hpower)
  have hden : Tendsto
      (fun r : ℕ => Upstream.finiteQPoch q q n *
        Upstream.finiteQPoch q (q ^ 2) (n + r + s))
      atTop (nhds (Upstream.finiteQPoch q q n *
        qPochhammerInfinity q (q ^ 2))) :=
    tendsto_const_nhds.mul hodd'
  have hmain := hnum.div hden (mul_ne_zero hfinite hoddInf)
  first | (have hsimpa_aux := hmain; simp [shiftedTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hmain; simp [shiftedTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hmain | (delta shiftedTerm; simpa [shiftedTerm] using hmain) | (convert hmain using 2 <;> first | rfl | (funext n; simp [shiftedTerm]) | simp [shiftedTerm]) | simpa [shiftedTerm] using hmain

theorem shiftedTerm_tsum_tendsto_zero
    (c q : ℂ) (hq : chapterDomain q) (s : ℕ) :
    Tendsto (fun r : ℕ => ∑' n : ℕ, shiftedTerm c q r s n)
      atTop (nhds 0) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    Chapter01.Heine.norm_sq_lt_one q hq
  obtain ⟨C, _hC0, hC⟩ := exists_shiftedTerm_norm_bound c q hq
  have hmajor : Summable
      (fun n : ℕ => C * ‖thetaNatTerm q (q ^ 2) n‖) :=
    (summable_thetaNatTerm q (q ^ 2) hq2).norm.mul_left C
  simpa using tendsto_tsum_of_dominated_convergence hmajor
    (fun n => shiftedTerm_tendsto_zero c q hq s n)
    (Eventually.of_forall fun r n => hC r s n)

theorem firstTerm_summable
    (q : ℂ) (hq : chapterDomain q) (r : ℕ) :
    Summable (firstTerm q r) := by
  first | (have hsimpa_aux := shiftedTerm_summable (-1) q hq r 0; simp only [firstTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := shiftedTerm_summable (-1) q hq r 0; simp only [firstTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | exact shiftedTerm_summable (-1) q hq r 0 | (delta firstTerm; simpa only [firstTerm] using shiftedTerm_summable (-1) q hq r 0) | simpa only [firstTerm] using shiftedTerm_summable (-1) q hq r 0

theorem secondTerm_summable
    (q : ℂ) (hq : chapterDomain q) (r : ℕ) :
    Summable (secondTerm q r) := by
  first | (have hsimpa_aux := shiftedTerm_summable (-q) q hq r 1; simp only [secondTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := shiftedTerm_summable (-q) q hq r 1; simp only [secondTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | exact shiftedTerm_summable (-q) q hq r 1 | (delta secondTerm; simpa only [secondTerm] using shiftedTerm_summable (-q) q hq r 1) | simpa only [secondTerm] using shiftedTerm_summable (-q) q hq r 1

/-! ## The corrected boundary-aware recurrence -/

theorem difference_zero
    (q : ℂ) (hq : chapterDomain q) (r : ℕ) :
    firstTerm q r 0 - secondTerm q r 0 = -firstTerm q (r + 1) 0 := by
  have hPr : Upstream.finiteQPoch q (q ^ 2) r ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
      (Chapter01.Heine.norm_sq_lt_one q hq) r
  have hPr1 : Upstream.finiteQPoch q (q ^ 2) (r + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
      (Chapter01.Heine.norm_sq_lt_one q hq) (r + 1)
  unfold firstTerm secondTerm shiftedTerm
  simp only [zero_add, add_zero, Upstream.finiteQPoch_zero, one_mul]
  field_simp [hPr, hPr1]
  rw [Upstream.finiteQPoch_succ]
  rw [show q * (q ^ 2) ^ r = q ^ (2 * r + 1) by
    rw [← pow_mul, pow_add, pow_one]
    ring]
  rw [show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add]
  ring

theorem difference_succ
    (q : ℂ) (hq : chapterDomain q) (r m : ℕ) :
    firstTerm q r (m + 1) - secondTerm q r (m + 1) =
      secondTerm q (r + 1) m - firstTerm q (r + 1) (m + 1) := by
  have hq2 := Chapter01.Heine.norm_sq_lt_one q hq
  have hqm : Upstream.finiteQPoch q q m ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq m
  have hqm1 : Upstream.finiteQPoch q q (m + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq (m + 1)
  have hodd1 : Upstream.finiteQPoch q (q ^ 2) (m + r + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2 _
  have hodd2 : Upstream.finiteQPoch q (q ^ 2) (m + r + 2) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2 _
  have hneg : Upstream.finiteQPoch (-q) q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq m
  unfold firstTerm secondTerm shiftedTerm
  rw [Chapter03.Entry_3_6_6.Watson.finitePoch_neg_one_succ]
  rw [Upstream.finiteQPoch_succ (-q) q m,
    Upstream.finiteQPoch_succ q q m]
  have hoddSucc := Upstream.finiteQPoch_succ q (q ^ 2) (m + r + 1)
  have hqFactor : 1 - q * q ^ m ≠ 0 := by
    intro hz
    apply hqm1
    rw [Upstream.finiteQPoch_succ, hz, mul_zero]
  have hoddFactor : 1 - q * (q ^ 2) ^ (m + r + 1) ≠ 0 := by
    intro hz
    apply hodd2
    rw [hoddSucc, hz, mul_zero]
  rw [show m + 1 + r + 0 = m + r + 1 by omega,
    show m + 1 + r + 1 = m + r + 2 by omega,
    show m + (r + 1) + 1 = m + r + 2 by omega,
    show m + 1 + (r + 1) = m + r + 2 by omega]
  rw [hoddSucc]
  field_simp [hqm, hqm1, hodd1, hodd2, hneg, hqFactor, hoddFactor]
  rw [show q * q ^ m = q ^ (m + 1) by rw [pow_succ]; ring]
  rw [show q * (q ^ 2) ^ (m + r + 1) =
      q ^ (2 * (m + r + 1) + 1) by
    rw [← pow_mul, pow_add, pow_one]
    ring]
  rw [show (m + r + 2) ^ 2 =
      (m + 1 + r) ^ 2 + (2 * (m + r + 1) + 1) by ring,
    pow_add]
  ring

theorem auxiliary_recurrence
    (q : ℂ) (hq : chapterDomain q) (r : ℕ) :
    auxiliary q r = -auxiliary q (r + 1) := by
  have hfirst := firstTerm_summable q hq r
  have hsecond := secondTerm_summable q hq r
  have hdiff := hfirst.sub hsecond
  have hsplit := hdiff.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  have hfirstNext := firstTerm_summable q hq (r + 1)
  have hsecondNext := secondTerm_summable q hq (r + 1)
  have hfirstTail : Summable (fun m : ℕ => firstTerm q (r + 1) (m + 1)) :=
    (summable_nat_add_iff 1).2 hfirstNext
  have hfirstSplit := hfirstNext.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hfirstSplit
  unfold auxiliary
  rw [← hfirst.tsum_sub hsecond]
  calc
    (∑' n : ℕ, (firstTerm q r n - secondTerm q r n)) =
        (firstTerm q r 0 - secondTerm q r 0) +
          ∑' m : ℕ, (firstTerm q r (m + 1) -
            secondTerm q r (m + 1)) := hsplit.symm
    _ = -firstTerm q (r + 1) 0 +
          ∑' m : ℕ, (secondTerm q (r + 1) m -
            firstTerm q (r + 1) (m + 1)) := by
      rw [difference_zero q hq r]
      congr 1
      apply tsum_congr
      exact difference_succ q hq r
    _ = -firstTerm q (r + 1) 0 +
          ((∑' m : ℕ, secondTerm q (r + 1) m) -
            ∑' m : ℕ, firstTerm q (r + 1) (m + 1)) := by
      rw [hsecondNext.tsum_sub hfirstTail]
    _ = -((∑' n : ℕ, firstTerm q (r + 1) n) -
          ∑' n : ℕ, secondTerm q (r + 1) n) := by
      rw [← hfirstSplit]
      ring

theorem auxiliary_tendsto_zero
    (q : ℂ) (hq : chapterDomain q) :
    Tendsto (auxiliary q) atTop (nhds 0) := by
  have hfirst := shiftedTerm_tsum_tendsto_zero (-1) q hq 0
  have hsecond := shiftedTerm_tsum_tendsto_zero (-q) q hq 1
  first | (have hsimpa_aux := hfirst.sub hsecond; simp only [auxiliary, firstTerm, secondTerm, sub_zero] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := hfirst.sub hsecond; simp only [auxiliary, firstTerm, secondTerm, sub_zero] at hsimpa_aux ⊢; exact hsimpa_aux)
        | exact hfirst.sub hsecond
        | (delta auxiliary; simpa only [auxiliary, firstTerm, secondTerm, sub_zero] using hfirst.sub hsecond)
        | (delta firstTerm; simpa only [auxiliary, firstTerm, secondTerm, sub_zero] using hfirst.sub hsecond)
        | (delta secondTerm; simpa only [auxiliary, firstTerm, secondTerm, sub_zero] using hfirst.sub hsecond)
        | (delta sub_zero; simpa only [auxiliary, firstTerm, secondTerm, sub_zero] using hfirst.sub hsecond)
        | simpa only [auxiliary, firstTerm, secondTerm, sub_zero] using hfirst.sub hsecond

theorem auxiliary_zero
    (q : ℂ) (hq : chapterDomain q) : auxiliary q 0 = 0 := by
  have hnorm : ∀ r : ℕ, ‖auxiliary q r‖ = ‖auxiliary q 0‖ := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        calc
          ‖auxiliary q (r + 1)‖ = ‖-auxiliary q (r + 1)‖ :=
            (norm_neg _).symm
          _ = ‖auxiliary q r‖ := by
            rw [auxiliary_recurrence q hq r]
          _ = ‖auxiliary q 0‖ := ih
  have hlimit : Tendsto (fun r : ℕ => ‖auxiliary q r‖) atTop (nhds 0) :=
    by simpa using (auxiliary_tendsto_zero q hq).norm
  have hconst : Tendsto (fun _ : ℕ => ‖auxiliary q 0‖) atTop (nhds 0) := by
    convert hlimit using 1 <;> (try rfl)
    funext r
    exact (hnorm r).symm
  have hz : ‖auxiliary q 0‖ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  exact norm_eq_zero.mp hz

theorem firstTerm_zero_eq_entry428 (q : ℂ) (n : ℕ) :
    firstTerm q 0 n = Chapter04.Entry_4_2_8.rightTerm q n := by
  simp [firstTerm, shiftedTerm, Chapter04.Entry_4_2_8.rightTerm]

theorem secondTerm_zero_eq_rightTerm (q : ℂ) (n : ℕ) :
    secondTerm q 0 n = rightTerm q n := by
  simp [secondTerm, shiftedTerm, rightTerm]

theorem auxiliary_zero_eq_series_difference (q : ℂ) :
    auxiliary q 0 = Chapter04.Entry_4_2_8.rightSeries q - rightSeries q := by
  unfold auxiliary Chapter04.Entry_4_2_8.rightSeries rightSeries
  rw [tsum_congr (firstTerm_zero_eq_entry428 q),
    tsum_congr (secondTerm_zero_eq_rightTerm q)]

theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ,
      Upstream.finiteQPoch q q n ≠ 0 ∧
        Upstream.finiteQPoch q (q ^ 2) (n + 1) ≠ 0 := by
  intro n
  exact ⟨finiteEulerPochhammer_ne_zero q hq n,
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
      (Chapter01.Heine.norm_sq_lt_one q hq) (n + 1)⟩

theorem phiNeg_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg q ≠ 0 :=
  Chapter04.Entry_4_2_8.phiNeg_ne_zero q hq

theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    auxiliary q 0 = 0 ∧
      Chapter04.Entry_4_2_8.rightSeries q = rightSeries q := by
  have hzero := auxiliary_zero q hq
  refine ⟨hzero, ?_⟩
  rw [auxiliary_zero_eq_series_difference] at hzero
  exact sub_eq_zero.mp hzero

theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have h428 := Chapter04.Entry_4_2_8.identity q hq
  have hseries := (relationToSource q hq).2
  unfold Chapter04.Entry_4_2_8.statement at h428
  unfold statement
  exact h428.trans hseries

end RNotes.PartII.Chapter04.Entry_4_2_9


