-- Prove2me | Definitions.hex_6d.hex_a3.Def_RNotes_P2M_PartI_equation_8_2_23_aux
-- name    : RNotes_P2M_PartI_equation_8_2_23_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:25:44.233176+00:00
-- url     : https://prove2.me/theorems/6da34293-55cf-5c6c-82ad-d765ec830dea
-- title:
--   Lost Notebook formalization support module P2M.PartI.equation_8_2_23_aux
-- statement:
--   Support module `RNotes.P2M.PartI.equation_8_2_23_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.equation_8_2_23_aux of the rnote repository at d8d674d3.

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
# Helpers for `equation_8_2_23` (signed modified denominator limit).

Copies the module-private bridges from `entry_8_2_2.lean` (renamed with the
`e8223` prefix) and proves the canonical (`w = omega`) modified denominator
limit plus the conjugation step for `w = omega^2`.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology ComplexConjugate
open RNotes.PartI.Chapter08.Entry_8_2_2 (omega)
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant

private theorem e8223_pair (q : ℂ) (n : ℕ) :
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

private theorem e8223_bridge (q a : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ch08P q a n = Pa q a n ∧ ch08Q q a n = Qa q a n := by
  have hn' : ¬ n < 2 := by omega
  simp only [ch08P, ch08Q, if_neg hn', e8223_pair, Pa, Qa, Prod.fst, Prod.snd, eq_self, and_self]

private theorem e8223_poch_eq (b q : ℂ) :
    RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf b q =
      RamanujanLostNotebook.PartI.qPochInf b q := rfl

theorem e8223_roots (w : ℂ) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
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

private theorem e8223_conj_pair (q : ℂ) (n : ℕ) :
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

private theorem e8223_conjP (q a : ℂ) (n : ℕ) :
    conj (ch08P q a n) = ch08P (conj q) (conj a) n := by
  by_cases hn : n < 2
  · simp only [ch08P, if_pos hn, (e8223_conj_pair q n).1]
  · simp only [ch08P, if_neg hn, map_add, map_mul,
      (e8223_conj_pair q n).1, (e8223_conj_pair q (n - 1)).1]

private theorem e8223_conjQ (q a : ℂ) (n : ℕ) :
    conj (ch08Q q a n) = ch08Q (conj q) (conj a) n := by
  by_cases hn : n < 2
  · simp only [ch08Q, if_pos hn, (e8223_conj_pair q n).2]
  · simp only [ch08Q, if_neg hn, map_add, map_mul,
      (e8223_conj_pair q n).2, (e8223_conj_pair q (n - 1)).2]

private theorem e8223_conjPoch (b q : ℂ) :
    conj (qPochInf b q) = qPochInf (conj b) (conj q) :=
  RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.conj_qPochInf b q

/-- The canonical (`w = omega`) signed modified denominator limit. -/
theorem e8223_canonical (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ)
    (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q a (3 * (v : ℤ) + e + 1).toNat)
      atTop (nhds ((1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        ((1 - a * omega ^ 2) * qPochInf (omega ^ 2 * q) q -
          (1 - a * omega) * omega ^ (e - 1) * qPochInf (omega * q) q) *
        qPochInf q (q ^ 3))) := by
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
  let C : ℂ := qPochInf q (q ^ 3)
  let X0 : ℂ := 1 - a * omega ^ 2
  let Y0 : ℂ := 1 - a * omega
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
  have hU0 : U rVal q 0 = A * (qPochInf (q ^ 2) (q ^ 3)) := by
    simpa only [U, pow_zero, one_mul, A, e8223_poch_eq] using
      confluentF_rVal_one q hq
  have hV0 : V sVal q 0 = Ap * (qPochInf (q ^ 2) (q ^ 3)) := by
    simpa only [V, pow_zero, one_mul, Ap, e8223_poch_eq] using
      confluentF_sVal_one q hq
  have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * qPochInf (q ^ 2) (q ^ 3)) := by
    simp only [U, A, C, pow_one]
    rw [confluentF_rVal_q q hq]
    rfl
  have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * Ap * C - omega * Ap * qPochInf (q ^ 2) (q ^ 3)) := by
    simp only [V, Ap, C, pow_one]
    rw [confluentF_sVal_q q hq]
    rfl
  have hUd : U rVal q 0 - U rVal q 1 = -omega ^ 2 * A * C := by
    rw [hU0, hU1]
    simp only [rVal]
    linear_combination (-(A * qPochInf (q ^ 2) (q ^ 3))) * hw3
  have hVd : V sVal q 1 - V sVal q 0 = omega * Ap * C := by
    rw [hV0, hV1]
    simp only [sVal]
    linear_combination (omega * Ap * C + Ap * qPochInf (q ^ 2) (q ^ 3)) * hw3
  have hlim : Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * Qa q a (idx v)) atTop
      (nhds (((V sVal q 1 - V sVal q 0) * (rVal ^ j * X0) +
        (U rVal q 0 - U rVal q 1) * (sVal ^ j * Y0)) / (sVal - rVal))) := by
    have hQ : (fun v : ℕ => (-1 : ℂ) ^ v * Qa q a (idx v)) =
        (fun v : ℕ => ((V sVal q 1 - V sVal q 0) * ((-1 : ℂ) ^ v * Ut q a (idx v)) +
          (U rVal q 0 - U rVal q 1) * ((-1 : ℂ) ^ v * Vt q a (idx v))) / (sVal - rVal)) := by
      funext v
      rw [Qa_basis_UV q a hq (idx v)]
      simp only [Ut, Vt]
      ring
    rw [hQ]
    have h := (hUt_signed.const_mul (V sVal q 1 - V sVal q 0)).add
      (hVt_signed.const_mul (U rVal q 0 - U rVal q 1)) |>.div_const (sVal - rVal)
    convert h using 1
  have hval : ((V sVal q 1 - V sVal q 0) * (rVal ^ j * X0) +
        (U rVal q 0 - U rVal q 1) * (sVal ^ j * Y0)) / (sVal - rVal) =
      (1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        ((1 - a * omega ^ 2) * qPochInf (omega ^ 2 * q) q -
          (1 - a * omega) * omega ^ (e - 1) * qPochInf (omega * q) q) *
        qPochInf q (q ^ 3) := by
    show _ = (1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        (X0 * Ap - Y0 * omega ^ (e - 1) * A) * C
    set R : ℂ := (-omega) ^ (e + 1) with hR
    set W : ℂ := omega ^ (e + 1) with hW
    have hsj0 : sVal ^ j = omega ^ j * rVal ^ j := by
      rw [sVal, rVal]
      rw [show (-(omega ^ 2)) = omega * (-omega) by ring]
      rw [mul_pow]
    have hrj0 : rVal ^ j = (-omega) ^ j := rfl
    have hwj : omega ^ j = omega ^ (e + 1) := by
      rw [← hjz, zpow_natCast]
    have hjpow : (-omega) ^ j = (-omega) ^ (e + 1) := by
      rw [← zpow_natCast (-omega) j, hjz]
    have hsj : sVal ^ j = W * R := by
      rw [hsj0, hrj0, hwj, hjpow, ← hW, ← hR]
    have hrj : rVal ^ j = R := by
      rw [hrj0, hjpow, ← hR]
    have hsr' : sVal - rVal = omega * (1 - omega) := by
      rw [sVal, rVal]
      ring
    have hwm2 : omega ^ (-2 : ℤ) = omega := by
      rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg]
      rw [show omega ^ (2 : ℤ) = omega ^ 2 by norm_num]
      exact inv_eq_of_mul_eq_one_right (by
        rw [← pow_succ]
        norm_num
        exact hw3)
    have hWm1 : omega ^ (e - 1) = W * omega := by
      rw [show e - 1 = (e + 1) + (-2 : ℤ) by ring, zpow_add₀ hw0, hwm2, ← hW]
    have homega : (1 - omega) * (1 - omega ^ 2) = 3 := by
      have h := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
      linear_combination hw3 - h
    have homega_ne_one : omega ≠ 1 := by
      intro h
      have h2 := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
      rw [h] at h2
      norm_num at h2
    have h1m : 1 - omega ≠ 0 := sub_ne_zero.mpr (Ne.symm homega_ne_one)
    have hkey' : (1 / 3 : ℂ) * (1 - omega ^ 2) * (1 - omega) = 1 := by
      rw [show (1 / 3 : ℂ) * (1 - omega ^ 2) * (1 - omega) =
        ((1 - omega) * (1 - omega ^ 2)) / 3 by ring]
      rw [homega]
      norm_num
    rw [hVd, hUd, hsj, hrj, hsr', hWm1]
    rw [div_eq_iff (mul_ne_zero hw0 h1m)]
    linear_combination (-(R * C * omega * (X0 * Ap - Y0 * (W * omega) * A))) * hkey'
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [hlarge] with v hv
  rw [hidx v, (e8223_bridge q a (idx v) hv).2]

/-- The conjugated (`w = omega^2`) signed modified denominator limit. -/
theorem e8223_conjugate (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ)
    (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q a (3 * (v : ℤ) + e + 1).toNat)
      atTop (nhds ((1 / 3 : ℂ) * (-(omega ^ 2)) ^ (e + 1) * (1 - (omega ^ 2) ^ 2) *
        ((1 - a * (omega ^ 2) ^ 2) * qPochInf ((omega ^ 2) ^ 2 * q) q -
          (1 - a * omega ^ 2) * (omega ^ 2) ^ (e - 1) * qPochInf (omega ^ 2 * q) q) *
        qPochInf q (q ^ 3))) := by
  have hqc : ‖conj q‖ < 1 := by simpa only [Complex.norm_conj] using hq
  have ht := e8223_canonical (conj q) hqc (conj a) e he
  have hc : Tendsto (fun v : ℕ => conj ((-1 : ℂ) ^ v * ch08Q (conj q) (conj a) (3 * (v : ℤ) + e + 1).toNat))
      atTop (nhds (conj ((1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        ((1 - conj a * omega ^ 2) * qPochInf (omega ^ 2 * conj q) (conj q) -
          (1 - conj a * omega) * omega ^ (e - 1) * qPochInf (omega * conj q) (conj q)) *
        qPochInf (conj q) ((conj q) ^ 3)))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ht
  have hfun : (fun v : ℕ => conj ((-1 : ℂ) ^ v * ch08Q (conj q) (conj a) (3 * (v : ℤ) + e + 1).toNat)) =
      (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q a (3 * (v : ℤ) + e + 1).toNat) := by
    funext v
    rw [map_mul, map_pow, map_neg, map_one, e8223_conjQ]
    simp
  rw [hfun] at hc
  have hlim : conj ((1 / 3 : ℂ) * (-omega) ^ (e + 1) * (1 - omega ^ 2) *
        ((1 - conj a * omega ^ 2) * qPochInf (omega ^ 2 * conj q) (conj q) -
          (1 - conj a * omega) * omega ^ (e - 1) * qPochInf (omega * conj q) (conj q)) *
        qPochInf (conj q) ((conj q) ^ 3)) =
      (1 / 3 : ℂ) * (-(omega ^ 2)) ^ (e + 1) * (1 - (omega ^ 2) ^ 2) *
        ((1 - a * (omega ^ 2) ^ 2) * qPochInf ((omega ^ 2) ^ 2 * q) q -
          (1 - a * omega ^ 2) * (omega ^ 2) ^ (e - 1) * qPochInf (omega ^ 2 * q) q) *
        qPochInf q (q ^ 3) := by
    simp only [map_mul, map_pow, map_zpow₀, map_neg, map_one, map_sub, map_div₀, map_ofNat,
      Complex.conj_conj, e8223_conjPoch, conj_omega_822]
  rw [hlim] at hc
  exact hc

end RamanujanLostNotebook.PartI


