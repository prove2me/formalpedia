-- Prove2me | Definitions.hex_1e.hex_1a.Def_RNotes_P2M_PartI_equation_8_2_22_aux
-- name    : RNotes_P2M_PartI_equation_8_2_22_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:25:26.619514+00:00
-- url     : https://prove2.me/theorems/1e1adcf7-0921-5628-add5-f823b4d66548
-- title:
--   Lost Notebook formalization support module P2M.PartI.equation_8_2_22_aux
-- statement:
--   Support module `RNotes.P2M.PartI.equation_8_2_22_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.equation_8_2_22_aux of the rnote repository at d8d674d3.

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
# Helpers for `equation_8_2_22` (signed modified numerator limit).

Copies the module-private bridges from `entry_8_2_2.lean` (renamed with the
`e8222` prefix) and proves the canonical (`w = omega`) modified numerator limit
plus the conjugation step for `w = omega^2`.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology ComplexConjugate
open RNotes.PartI.Chapter08.Entry_8_2_2 (omega)
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant

private theorem e8222_pair (q : ℂ) (n : ℕ) :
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

private theorem e8222_bridge (q a : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ch08P q a n = Pa q a n ∧ ch08Q q a n = Qa q a n := by
  have hn' : ¬ n < 2 := by omega
  simp only [ch08P, ch08Q, if_neg hn', e8222_pair, Pa, Qa, Prod.fst, Prod.snd, eq_self, and_self]

private theorem e8222_poch_eq (b q : ℂ) :
    RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf b q =
      RamanujanLostNotebook.PartI.qPochInf b q := rfl

theorem e8222_roots (w : ℂ) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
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

private theorem e8222_conj_pair (q : ℂ) (n : ℕ) :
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

private theorem e8222_conjP (q a : ℂ) (n : ℕ) :
    conj (ch08P q a n) = ch08P (conj q) (conj a) n := by
  by_cases hn : n < 2
  · simp only [ch08P, if_pos hn, (e8222_conj_pair q n).1]
  · simp only [ch08P, if_neg hn, map_add, map_mul,
      (e8222_conj_pair q n).1, (e8222_conj_pair q (n - 1)).1]

private theorem e8222_conjPoch (b q : ℂ) :
    conj (qPochInf b q) = qPochInf (conj b) (conj q) :=
  RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.conj_qPochInf b q

/-- The canonical (`w = omega`) signed modified numerator limit. -/
theorem e8222_canonical (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ)
    (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08P q a (3 * (v : ℤ) + e + 1).toNat)
      atTop (nhds ((1 / 3 : ℂ) * (-omega) ^ e * (1 - omega ^ 2) *
        ((1 - a * omega ^ 2) * qPochInf (omega ^ 2 * q) q -
          (1 - a * omega) * omega ^ (e + 1) * qPochInf (omega * q) q) *
        qPochInf (q ^ 2) (q ^ 3))) := by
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
  let X0 : ℂ := 1 - a * omega ^ 2
  let Y0 : ℂ := 1 - a * omega
  have hA0 : A ≠ 0 := by
    dsimp only [A]
    change RNotes.qPochhammerInfinity (omega * q) q ≠ 0
    apply RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_mul, RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_norm_one, one_mul]
      exact hq
    · exact hq
  have hB0 : B ≠ 0 := by
    dsimp only [B]
    change RNotes.qPochhammerInfinity (q ^ 2) (q ^ 3) ≠ 0
    apply RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hsr : sVal - rVal ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
  have hr3 : rVal ^ 3 = -1 := by
    rw [rVal]
    rw [show (-omega) ^ 3 = -(omega ^ 3) by ring]
    rw [RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed]
  have hneg1 : ∀ v : ℕ, (-1 : ℂ) ^ v * (-1 : ℂ) ^ v = 1 := by
    intro v
    rw [← pow_add]
    rw [show v + v = 2 * v by ring]
    rw [pow_mul]
    norm_num
  let X : ℕ → ℂ := fun v => Ut q a (idx v) / rVal ^ idx v
  let Y : ℕ → ℂ := fun v => Vt q a (idx v) / sVal ^ idx v
  have hX : Tendsto X atTop (nhds X0) := by
    have h := (Ut_div_pow_tendsto q a hq).comp hi
    change Tendsto X atTop (nhds (1 + a * sVal)) at h
    simpa only [X0, sVal, mul_neg, sub_eq_add_neg] using h
  have hY : Tendsto Y atTop (nhds Y0) := by
    have h := (Vt_div_pow_tendsto q a hq).comp hi
    change Tendsto Y atTop (nhds (1 + a * rVal)) at h
    simpa only [Y0, rVal, mul_neg, sub_eq_add_neg] using h
  have hpowU (v : ℕ) : rVal ^ idx v = (-1 : ℂ) ^ v * rVal ^ j := by
    dsimp only [idx]
    rw [pow_add, pow_mul, hr3]
  have hpowV (v : ℕ) : sVal ^ idx v = (-1 : ℂ) ^ v * sVal ^ j := by
    dsimp only [idx]
    rw [pow_add, pow_mul]
    rw [show sVal ^ 3 = -1 by
      rw [sVal]
      rw [show (-(omega ^ 2)) ^ 3 = -(omega ^ 2) ^ 3 by ring]
      rw [show (omega ^ 2) ^ 3 = omega ^ 6 by ring]
      rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul,
        RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed, one_pow]]
  have hUt_signed : Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * Ut q a (idx v)) atTop
      (nhds (rVal ^ j * X0)) := by
    have hEq : (fun v : ℕ => (-1 : ℂ) ^ v * Ut q a (idx v)) =
        (fun v : ℕ => rVal ^ j * X v) := by
      funext v
      have hXv : Ut q a (idx v) = rVal ^ idx v * X v := by
        dsimp only [X]
        field_simp [pow_ne_zero (idx v) rVal_ne_zero]
      rw [hXv, hpowU v]
      calc
        (-1 : ℂ) ^ v * ((-1 : ℂ) ^ v * rVal ^ j * X v)
            = ((-1 : ℂ) ^ v * (-1 : ℂ) ^ v) * (rVal ^ j * X v) := by ring
        _ = rVal ^ j * X v := by rw [hneg1 v, one_mul]
    rw [hEq]
    exact hX.const_mul (rVal ^ j)
  have hVt_signed : Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * Vt q a (idx v)) atTop
      (nhds (sVal ^ j * Y0)) := by
    have hEq : (fun v : ℕ => (-1 : ℂ) ^ v * Vt q a (idx v)) =
        (fun v : ℕ => sVal ^ j * Y v) := by
      funext v
      have hYv : Vt q a (idx v) = sVal ^ idx v * Y v := by
        dsimp only [Y]
        field_simp [pow_ne_zero (idx v) sVal_ne_zero]
      rw [hYv, hpowV v]
      calc
        (-1 : ℂ) ^ v * ((-1 : ℂ) ^ v * sVal ^ j * Y v)
            = ((-1 : ℂ) ^ v * (-1 : ℂ) ^ v) * (sVal ^ j * Y v) := by ring
        _ = sVal ^ j * Y v := by rw [hneg1 v, one_mul]
    rw [hEq]
    exact hY.const_mul (sVal ^ j)
  have hU0 : U rVal q 0 = A * B := by
    simpa only [U, pow_zero, one_mul, A, B, e8222_poch_eq] using
      confluentF_rVal_one q hq
  have hV0 : V sVal q 0 = Ap * B := by
    simpa only [V, pow_zero, one_mul, Ap, B, e8222_poch_eq] using
      confluentF_sVal_one q hq
  have hlim : Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * Pa q a (idx v)) atTop
      (nhds (B * (A * sVal ^ j * Y0 - Ap * rVal ^ j * X0) / (sVal - rVal))) := by
    have hP : (fun v : ℕ => (-1 : ℂ) ^ v * Pa q a (idx v)) =
        (fun v : ℕ => (U rVal q 0 * ((-1 : ℂ) ^ v * Vt q a (idx v)) -
          V sVal q 0 * ((-1 : ℂ) ^ v * Ut q a (idx v))) / (sVal - rVal)) := by
      funext v
      rw [Pa_basis_UV q a hq (idx v)]
      simp only [Ut, Vt]
      ring
    rw [hP]
    have h := (hVt_signed.const_mul (U rVal q 0)).sub (hUt_signed.const_mul (V sVal q 0)) |>.div_const (sVal - rVal)
    have h' : Tendsto (fun v : ℕ => (U rVal q 0 * ((-1 : ℂ) ^ v * Vt q a (idx v)) -
          V sVal q 0 * ((-1 : ℂ) ^ v * Ut q a (idx v))) / (sVal - rVal)) atTop
        (nhds ((A * B * (sVal ^ j * Y0) - Ap * B * (rVal ^ j * X0)) / (sVal - rVal))) := by
      simpa only [hU0, hV0] using h
    convert h' using 1
    ring
  have hval : B * (A * sVal ^ j * Y0 - Ap * rVal ^ j * X0) / (sVal - rVal) =
      (1 / 3 : ℂ) * (-omega) ^ e * (1 - omega ^ 2) *
        ((1 - a * omega ^ 2) * qPochInf (omega ^ 2 * q) q -
          (1 - a * omega) * omega ^ (e + 1) * qPochInf (omega * q) q) *
        qPochInf (q ^ 2) (q ^ 3) := by
    show _ = (1 / 3 : ℂ) * (-omega) ^ e * (1 - omega ^ 2) *
        (X0 * Ap - Y0 * omega ^ (e + 1) * A) * B
    have hsj : sVal ^ j = omega ^ j * rVal ^ j := by
      rw [sVal, rVal]
      rw [show (-(omega ^ 2)) = omega * (-omega) by ring]
      rw [mul_pow]
    have hrj : rVal ^ j = (-omega) ^ j := rfl
    have hsr' : sVal - rVal = omega * (1 - omega) := by
      rw [sVal, rVal]
      ring
    have hwj : omega ^ j = omega ^ (e + 1) := by
      rw [← hjz, zpow_natCast]
    have hjpow : (-omega) ^ j = (-omega) ^ e * (-omega) := by
      rw [← zpow_natCast (-omega) j, hjz, zpow_add_one₀ (neg_ne_zero.mpr hw0)]
    have homega : (1 - omega) * (1 - omega ^ 2) = 3 := by
      have h := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
      linear_combination hw3 - h
    have homega_ne_one : omega ≠ 1 := by
      intro h
      have h2 := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
      rw [h] at h2
      norm_num at h2
    have h1m : 1 - omega ≠ 0 := sub_ne_zero.mpr (Ne.symm homega_ne_one)
    have hinv : (1 - omega)⁻¹ = (1 - omega ^ 2) / 3 := by
      rw [eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)]
      rw [← homega]
      field_simp [h1m]
    have hcoef : -rVal ^ j / (sVal - rVal) = (-omega) ^ e * (1 - omega ^ 2) / 3 := by
      rw [hrj, hsr', hjpow]
      have hcancel : -((-omega) ^ e * (-omega)) / (omega * (1 - omega)) =
          (-omega) ^ e / (1 - omega) := by
        rw [div_eq_div_iff (mul_ne_zero hw0 h1m) h1m]
        ring
      rw [hcancel, div_eq_mul_inv, hinv]
      ring
    have hstep : B * (A * sVal ^ j * Y0 - Ap * rVal ^ j * X0) / (sVal - rVal)
        = -B * (-rVal ^ j / (sVal - rVal)) * (A * omega ^ (e + 1) * Y0 - Ap * X0) := by
      rw [hsj, hwj]
      field_simp [hsr]
    rw [hstep, hcoef]
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [hlarge] with v hv
  rw [hidx v, (e8222_bridge q a (idx v) hv).1]

/-- The conjugated (`w = omega^2`) signed modified numerator limit. -/
theorem e8222_conjugate (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ)
    (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08P q a (3 * (v : ℤ) + e + 1).toNat)
      atTop (nhds ((1 / 3 : ℂ) * (-(omega ^ 2)) ^ e * (1 - (omega ^ 2) ^ 2) *
        ((1 - a * (omega ^ 2) ^ 2) * qPochInf ((omega ^ 2) ^ 2 * q) q -
          (1 - a * omega ^ 2) * (omega ^ 2) ^ (e + 1) * qPochInf (omega ^ 2 * q) q) *
        qPochInf (q ^ 2) (q ^ 3))) := by
  have hqc : ‖conj q‖ < 1 := by simpa only [Complex.norm_conj] using hq
  have ht := e8222_canonical (conj q) hqc (conj a) e he
  have hc : Tendsto (fun v : ℕ => conj ((-1 : ℂ) ^ v * ch08P (conj q) (conj a) (3 * (v : ℤ) + e + 1).toNat))
      atTop (nhds (conj ((1 / 3 : ℂ) * (-omega) ^ e * (1 - omega ^ 2) *
        ((1 - conj a * omega ^ 2) * qPochInf (omega ^ 2 * conj q) (conj q) -
          (1 - conj a * omega) * omega ^ (e + 1) * qPochInf (omega * conj q) (conj q)) *
        qPochInf ((conj q) ^ 2) ((conj q) ^ 3)))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ht
  have hfun : (fun v : ℕ => conj ((-1 : ℂ) ^ v * ch08P (conj q) (conj a) (3 * (v : ℤ) + e + 1).toNat)) =
      (fun v : ℕ => (-1 : ℂ) ^ v * ch08P q a (3 * (v : ℤ) + e + 1).toNat) := by
    funext v
    rw [map_mul, map_pow, map_neg, map_one, e8222_conjP]
    simp
  rw [hfun] at hc
  have hlim : conj ((1 / 3 : ℂ) * (-omega) ^ e * (1 - omega ^ 2) *
        ((1 - conj a * omega ^ 2) * qPochInf (omega ^ 2 * conj q) (conj q) -
          (1 - conj a * omega) * omega ^ (e + 1) * qPochInf (omega * conj q) (conj q)) *
        qPochInf ((conj q) ^ 2) ((conj q) ^ 3)) =
      (1 / 3 : ℂ) * (-(omega ^ 2)) ^ e * (1 - (omega ^ 2) ^ 2) *
        ((1 - a * (omega ^ 2) ^ 2) * qPochInf ((omega ^ 2) ^ 2 * q) q -
          (1 - a * omega ^ 2) * (omega ^ 2) ^ (e + 1) * qPochInf (omega ^ 2 * q) q) *
        qPochInf (q ^ 2) (q ^ 3) := by
    simp only [map_mul, map_pow, map_zpow₀, map_neg, map_one, map_sub, map_div₀, map_ofNat,
      Complex.conj_conj, e8222_conjPoch, conj_omega_822]
  rw [hlim] at hc
  exact hc

end RamanujanLostNotebook.PartI


