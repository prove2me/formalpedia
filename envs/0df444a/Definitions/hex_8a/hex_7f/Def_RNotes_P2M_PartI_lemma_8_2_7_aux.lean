-- Prove2me | Definitions.hex_8a.hex_7f.Def_RNotes_P2M_PartI_lemma_8_2_7_aux
-- name    : RNotes_P2M_PartI_lemma_8_2_7_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:17.593955+00:00
-- url     : https://prove2.me/theorems/8a7f440d-840e-5362-ab87-7a1cfa0bac24
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_8_2_7_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_8_2_7_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_8_2_7_aux of the rnote repository at d8d674d3.

import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helpers for `lemma_8_2_7` (signed denominator limits).

Copies the module-private bridges from `entry_8_2_2.lean` (renamed with the
`l827` prefix) and proves the canonical (`w = omega`) denominator limit plus the
conjugation step for `w = omega^2`.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology ComplexConjugate
open RNotes.PartI.Chapter08.Entry_8_2_2 (omega)
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant

private theorem l827_pair (q : ℂ) (n : ℕ) :
    ch08PQ0 q n = (P q n, Q q n) := by
  have h : ∀ k : ℕ, ch08PQ0 q k = (P q k, Q q k) ∧
      ch08PQ0 q (k + 1) = (P q (k + 1), Q q (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change ((1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).1 -
          (ch08PQ0 q k).1,
        (1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).2 -
          (ch08PQ0 q k).2) = (P q (k + 2), Q q (k + 2))
      rw [ih.1, ih.2, P_recurrence, Q_recurrence]
  exact (h n).1

private theorem l827_bridge (q a : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ch08P q a n = Pa q a n ∧ ch08Q q a n = Qa q a n := by
  have hn' : ¬ n < 2 := by omega
  simp only [ch08P, ch08Q, if_neg hn', l827_pair, Pa, Qa, Prod.fst, Prod.snd, eq_self, and_self]

private theorem l827_poch_eq (b q : ℂ) :
    RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf b q =
      RamanujanLostNotebook.PartI.qPochInf b q := rfl

theorem l827_roots (w : ℂ) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    w = omega ∨ w = omega ^ 2 := by
  have hp : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    linear_combination hw
  have hpoly : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hw1)
  have ho := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
  have ho3 := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed
  have h : (w - omega) * (w - omega ^ 2) = 0 := by
    linear_combination hpoly - w * ho + ho3
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private theorem l827_conj_pair (q : ℂ) (n : ℕ) :
    conj (ch08PQ0 q n).1 = (ch08PQ0 (conj q) n).1 ∧
    conj (ch08PQ0 q n).2 = (ch08PQ0 (conj q) n).2 := by
  let rel : ℕ → Prop := fun k =>
    conj (ch08PQ0 q k).1 = (ch08PQ0 (conj q) k).1 ∧
    conj (ch08PQ0 q k).2 = (ch08PQ0 (conj q) k).2
  have h : ∀ k : ℕ, rel k ∧ rel (k + 1) := by
    intro k
    induction k with
    | zero => constructor <;> simp [rel, ch08PQ0]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h0 := ih.1
      have h1 := ih.2
      dsimp only [rel] at h0 h1
      change rel (k + 2)
      dsimp only [rel]
      change
        conj ((1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).1 -
          (ch08PQ0 q k).1) =
          (1 + (conj q) ^ (k + 1)) * (ch08PQ0 (conj q) (k + 1)).1 -
            (ch08PQ0 (conj q) k).1 ∧
        conj ((1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).2 -
          (ch08PQ0 q k).2) =
          (1 + (conj q) ^ (k + 1)) * (ch08PQ0 (conj q) (k + 1)).2 -
            (ch08PQ0 (conj q) k).2
      simp only [map_sub, map_mul, map_add, map_one, map_pow,
        h0.1, h0.2, h1.1, h1.2, eq_self, and_self]
  exact (h n).1

private theorem l827_conjP (q a : ℂ) (n : ℕ) :
    conj (ch08P q a n) = ch08P (conj q) (conj a) n := by
  by_cases hn : n < 2
  · simp only [ch08P, if_pos hn, (l827_conj_pair q n).1]
  · simp only [ch08P, if_neg hn, map_add, map_mul,
      (l827_conj_pair q n).1, (l827_conj_pair q (n - 1)).1]

private theorem l827_conjQ (q a : ℂ) (n : ℕ) :
    conj (ch08Q q a n) = ch08Q (conj q) (conj a) n := by
  by_cases hn : n < 2
  · simp only [ch08Q, if_pos hn, (l827_conj_pair q n).2]
  · simp only [ch08Q, if_neg hn, map_add, map_mul,
      (l827_conj_pair q n).2, (l827_conj_pair q (n - 1)).2]

private theorem l827_conjPoch (b q : ℂ) :
    conj (qPochInf b q) = qPochInf (conj b) (conj q) :=
  RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.conj_qPochInf b q

/-- The canonical (`w = omega`) signed denominator limit. -/
theorem l827_canonical (q : ℂ) (hq : ‖q‖ < 1)
    (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q 0 (3 * (v : ℤ) + e + 1).toNat)
      atTop (nhds ((1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ (e - 1)) *
        qPochInf (omega * q) q * qPochInf q (q ^ 3))) := by
  let j : ℕ := (e + 1).toNat
  let idx : ℕ → ℕ := fun v => 3 * v + j
  have hjz : ((j : ℕ) : ℤ) = e + 1 := by
    simp only [j]
    apply Int.toNat_of_nonneg
    rcases he with h | h | h <;> omega
  have hw3 : omega ^ 3 = 1 :=
    RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed
  have hw0 : omega ≠ 0 := by
    intro h
    rw [h] at hw3
    norm_num at hw3
  have hidx (v : ℕ) : (3 * (v : ℤ) + e + 1).toNat = idx v := by
    rcases he with h | h | h <;> subst e <;> simp only [idx, j] <;> omega
  have hi : Tendsto idx atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    refine ⟨b, ?_⟩
    intro v hv
    dsimp only [idx]
    omega
  have hlarge : ∀ᶠ v : ℕ in atTop, 2 ≤ idx v := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
    dsimp only [idx]
    omega
  let A : ℂ := qPochInf (omega * q) q
  let Ap : ℂ := qPochInf (omega ^ 2 * q) q
  let B : ℂ := qPochInf (q ^ 2) (q ^ 3)
  let C : ℂ := qPochInf q (q ^ 3)
  have hA0 : A ≠ 0 := by
    dsimp only [A]
    change RNotes.qPochhammerInfinity (omega * q) q ≠ 0
    apply RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_mul, RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_norm_one, one_mul]
      exact hq
    · exact hq
  have hC0 : C ≠ 0 := by
    dsimp only [C]
    change RNotes.qPochhammerInfinity q (q ^ 3) ≠ 0
    apply RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    · exact hq
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hsr : sVal - rVal ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
  have hr3 : rVal ^ 3 = -1 := by
    rw [rVal]
    rw [show (-omega) ^ 3 = -(omega ^ 3) by ring]
    rw [RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed]
  have hs3 : sVal ^ 3 = -1 := by
    rw [sVal]
    rw [show (-(omega ^ 2)) ^ 3 = -(omega ^ 2) ^ 3 by ring]
    rw [show (omega ^ 2) ^ 3 = omega ^ 6 by ring]
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul,
      RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed, one_pow]
  have hneg1 : ∀ v : ℕ, (-1 : ℂ) ^ v * (-1 : ℂ) ^ v = 1 := by
    intro v
    rw [← pow_add]
    rw [show v + v = 2 * v by ring]
    rw [pow_mul]
    norm_num
  -- Signed mode limits.
  have hUlim : Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * U rVal q (idx v)) atTop (nhds (rVal ^ j)) := by
    have hF := RNotes.PartI.Chapter08.ConfluentBasis.confluentF_tendsto_one rVal q hq rVal_norm_one
    have hF' := hF.comp hi
    have hpow (v : ℕ) : rVal ^ idx v = (-1 : ℂ) ^ v * rVal ^ j := by
      dsimp only [idx]
      rw [pow_add, pow_mul, hr3]
    have hEq : (fun v : ℕ => (-1 : ℂ) ^ v * U rVal q (idx v)) =
        (fun v : ℕ => rVal ^ j * RNotes.PartI.Chapter08.ConfluentBasis.confluentF rVal q (q ^ idx v)) := by
      funext v
      dsimp only [U]
      rw [hpow v]
      calc
        (-1 : ℂ) ^ v * ((-1 : ℂ) ^ v * rVal ^ j *
            RNotes.PartI.Chapter08.ConfluentBasis.confluentF rVal q (q ^ idx v))
            = ((-1 : ℂ) ^ v * (-1 : ℂ) ^ v) *
              (rVal ^ j * RNotes.PartI.Chapter08.ConfluentBasis.confluentF rVal q (q ^ idx v)) := by ring
        _ = rVal ^ j * RNotes.PartI.Chapter08.ConfluentBasis.confluentF rVal q (q ^ idx v) := by
          rw [hneg1 v, one_mul]
    rw [hEq]
    simpa using hF'.const_mul (rVal ^ j)
  have hVlim : Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * V sVal q (idx v)) atTop (nhds (sVal ^ j)) := by
    have hF := RNotes.PartI.Chapter08.ConfluentBasis.confluentF_tendsto_one sVal q hq sVal_norm_one
    have hF' := hF.comp hi
    have hpow (v : ℕ) : sVal ^ idx v = (-1 : ℂ) ^ v * sVal ^ j := by
      dsimp only [idx]
      rw [pow_add, pow_mul, hs3]
    have hEq : (fun v : ℕ => (-1 : ℂ) ^ v * V sVal q (idx v)) =
        (fun v : ℕ => sVal ^ j * RNotes.PartI.Chapter08.ConfluentBasis.confluentF sVal q (q ^ idx v)) := by
      funext v
      dsimp only [V]
      rw [hpow v]
      calc
        (-1 : ℂ) ^ v * ((-1 : ℂ) ^ v * sVal ^ j *
            RNotes.PartI.Chapter08.ConfluentBasis.confluentF sVal q (q ^ idx v))
            = ((-1 : ℂ) ^ v * (-1 : ℂ) ^ v) *
              (sVal ^ j * RNotes.PartI.Chapter08.ConfluentBasis.confluentF sVal q (q ^ idx v)) := by ring
        _ = sVal ^ j * RNotes.PartI.Chapter08.ConfluentBasis.confluentF sVal q (q ^ idx v) := by
          rw [hneg1 v, one_mul]
    rw [hEq]
    simpa using hF'.const_mul (sVal ^ j)
  -- Boundary values.
  have hU0 : U rVal q 0 = A * B := by
    simpa only [U, pow_zero, one_mul, A, B, l827_poch_eq] using
      confluentF_rVal_one q hq
  have hV0 : V sVal q 0 = Ap * B := by
    simpa only [V, pow_zero, one_mul, Ap, B, l827_poch_eq] using
      confluentF_sVal_one q hq
  have hUd : U rVal q 0 - U rVal q 1 = -omega ^ 2 * A * C := by
    simpa only [U, pow_zero, pow_one, one_mul, rVal, neg_mul, sub_neg_eq_add,
      A, C, l827_poch_eq]
      using confluentF_rVal_one_plus_omega_q q hq
  have hVd : V sVal q 1 - V sVal q 0 = omega * Ap * C := by
    have h : V sVal q 0 - V sVal q 1 = -omega * Ap * C := by
      simpa only [V, pow_zero, pow_one, one_mul, sVal, neg_mul, sub_neg_eq_add,
        Ap, C, l827_poch_eq]
        using confluentF_sVal_one_plus_omega_sq_q q hq
    linear_combination -h
  -- The signed basis limit.
  have hlim : Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * Q q (idx v)) atTop
      (nhds (C * (omega * Ap * rVal ^ j - omega ^ 2 * A * sVal ^ j) / (sVal - rVal))) := by
    have hQ : (fun v : ℕ => (-1 : ℂ) ^ v * Q q (idx v)) =
        (fun v : ℕ => ((V sVal q 1 - V sVal q 0) * ((-1 : ℂ) ^ v * U rVal q (idx v)) +
          (U rVal q 0 - U rVal q 1) * ((-1 : ℂ) ^ v * V sVal q (idx v))) / (sVal - rVal)) := by
      funext v
      rw [Q_basis q hq (idx v)]
      ring
    rw [hQ]
    have h := (hUlim.const_mul (V sVal q 1 - V sVal q 0)).add
      (hVlim.const_mul (U rVal q 0 - U rVal q 1)) |>.div_const (sVal - rVal)
    have h' : Tendsto (fun v : ℕ => ((V sVal q 1 - V sVal q 0) * ((-1 : ℂ) ^ v * U rVal q (idx v)) +
          (U rVal q 0 - U rVal q 1) * ((-1 : ℂ) ^ v * V sVal q (idx v))) / (sVal - rVal)) atTop
        (nhds (((omega * Ap * C) * rVal ^ j + (-omega ^ 2 * A * C) * sVal ^ j) / (sVal - rVal))) := by
      simpa only [hVd, hUd] using h
    convert h' using 1
    ring
  -- The final algebraic rewriting.
  have hval : C * (omega * Ap * rVal ^ j - omega ^ 2 * A * sVal ^ j) / (sVal - rVal) =
      (1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ (e - 1)) *
        qPochInf (omega * q) q * qPochInf q (q ^ 3) := by
    show _ = (1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
      (Ap / A - omega ^ (e - 1)) * A * C
    have hsj : sVal ^ j = omega ^ j * rVal ^ j := by
      rw [sVal, rVal]
      rw [show (-(omega ^ 2)) = omega * (-omega) by ring]
      rw [mul_pow]
    have hfac : omega * Ap * rVal ^ j - omega ^ 2 * A * sVal ^ j =
        omega * rVal ^ j * (Ap - A * omega ^ (j + 1)) := by
      rw [hsj]
      ring
    have hsr' : sVal - rVal = omega * (1 - omega) := by
      rw [sVal, rVal]
      ring
    have hpowj : omega ^ (j + 1) = omega ^ (e - 1) := by
      have hz : ((j + 1 : ℕ) : ℤ) = (e - 1) + 3 := by
        rw [Nat.cast_add, Nat.cast_one, hjz]
        omega
      rw [← zpow_natCast, hz, zpow_add₀ hw0]
      simp [hw3]
    have hrvalj : rVal ^ j = (-omega) ^ (e + 1) := by
      rw [rVal, ← hjz, zpow_natCast]
    have homega : (1 - omega) * (1 - omega ^ 2) = 3 := by
      have h := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
      linear_combination hw3 - h
    have homega_ne_one : omega ≠ 1 := by
      intro h
      have h2 := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
      rw [h] at h2
      norm_num at h2
    have h1m : 1 - omega ≠ 0 := sub_ne_zero.mpr (Ne.symm homega_ne_one)
    have hAp : Ap / A * A = Ap := div_mul_cancel₀ Ap hA0
    rw [hfac, hsr', hpowj, hrvalj, div_eq_iff (mul_ne_zero hw0 h1m)]
    linear_combination
      (-(1 / 3 : ℂ) * (-omega) ^ (e + 1) * omega * C *
        (Ap / A * A - A * omega ^ (e - 1))) * homega
        - ((-omega) ^ (e + 1) * omega * C) * hAp
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [hlarge] with v hv
  rw [hidx v, (l827_bridge q 0 (idx v) hv).2]
  simp [Qa]

/-- The conjugated (`w = omega^2`) signed denominator limit. -/
theorem l827_conjugate (q : ℂ) (hq : ‖q‖ < 1)
    (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q 0 (3 * (v : ℤ) + e + 1).toNat)
      atTop (nhds ((1 / 3 : ℂ) * (-(omega ^ 2)) ^ (e + 1) * (1 - (omega ^ 2) ^ 2) *
        (qPochInf ((omega ^ 2) ^ 2 * q) q / qPochInf (omega ^ 2 * q) q - (omega ^ 2) ^ (e - 1)) *
        qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3))) := by
  have hqc : ‖conj q‖ < 1 := by simpa only [Complex.norm_conj] using hq
  have ht := l827_canonical (conj q) hqc e he
  have hc : Tendsto (fun v : ℕ => conj ((-1 : ℂ) ^ v * ch08Q (conj q) 0 (3 * (v : ℤ) + e + 1).toNat))
      atTop (nhds (conj ((1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        (qPochInf (omega ^ 2 * conj q) (conj q) / qPochInf (omega * conj q) (conj q) -
          omega ^ (e - 1)) *
        qPochInf (omega * conj q) (conj q) * qPochInf (conj q) ((conj q) ^ 3)))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ht
  have hfun : (fun v : ℕ => conj ((-1 : ℂ) ^ v * ch08Q (conj q) 0 (3 * (v : ℤ) + e + 1).toNat)) =
      (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q 0 (3 * (v : ℤ) + e + 1).toNat) := by
    funext v
    rw [map_mul, map_pow, map_neg, map_one, l827_conjQ]
    simp
  rw [hfun] at hc
  have hlim : conj ((1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        (qPochInf (omega ^ 2 * conj q) (conj q) / qPochInf (omega * conj q) (conj q) -
          omega ^ (e - 1)) *
        qPochInf (omega * conj q) (conj q) * qPochInf (conj q) ((conj q) ^ 3)) =
      (1 / 3 : ℂ) * (-(omega ^ 2)) ^ (e + 1) * (1 - (omega ^ 2) ^ 2) *
        (qPochInf ((omega ^ 2) ^ 2 * q) q / qPochInf (omega ^ 2 * q) q - (omega ^ 2) ^ (e - 1)) *
        qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3) := by
    simp only [map_mul, map_pow, map_zpow₀, map_neg, map_one, map_sub, map_div₀, map_ofNat,
      Complex.conj_conj, l827_conjPoch, conj_omega_822]
  rw [hlim] at hc
  exact hc

end RamanujanLostNotebook.PartI


