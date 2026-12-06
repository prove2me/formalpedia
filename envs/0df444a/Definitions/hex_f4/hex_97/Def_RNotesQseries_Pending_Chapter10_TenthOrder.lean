-- Prove2me | Definitions.hex_f4.hex_97.Def_RNotesQseries_Pending_Chapter10_TenthOrder
-- name    : RNotesQseries_Pending_Chapter10_TenthOrder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:36:07.822469+00:00
-- url     : https://prove2.me/theorems/f4970ee4-fd27-5eff-84d4-0148b0812ab6
-- title:
--   q-series library module Pending.Chapter10_TenthOrder (rnote support copy)
-- statement:
--   Support module `Pending.Chapter10_TenthOrder` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 25 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter10_TenthOrder of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_7e.hex_54.Def_RNotesQseries_Pending_Chapter15_FormalDeriv
import Definitions.hex_e9.hex_69.Def_RNotesQseries_Pending_Chapter16_MBI_Proof

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 10 — Tenth-order mock theta functions φ and ψ

Chan's Ch10 main identity (Eq 10.10/10.15) involves the tenth-order
mock theta functions. This file defines them and states the target.
-/

namespace RNotesQseries.Pending.Ch10TenthOrder

open Filter
open PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.JTPFormalPSPentagonal
open RNotesQseries.Pending.Ch15FormalDeriv
open RNotesQseries.Pending.Ch16MBIProof







/-! ## Tenth-order `φ` and `ψ`

Chan/Ramanujan's tenth-order `φ` and `ψ` use the denominator
`(q;q²)_{n+1} = (1-q)(1-q³)⋯(1-q^{2n+1})`.  The coefficient definitions
below compute the inverse of each finite odd product by truncated convolution.
-/

























































/-! ### Low-degree coefficient checks

The next two kernel-normalization certificates match OEIS A053281 and A053282
through degree `25`.
-/









/-! ## Chan Eq. (10.15), formal target after `Q = q^(1/3)`

The displayed Eq. (10.15) in Chan is

```text
∑_{k,l,r,s} ρ_{r,s} (-1)^{k+l+r+s}
  (δ(k)-δ(r))(δ(l)-δ(s))
  q^((k²+l²+r²+3rs+s²+3r+3s+1)/3)
= - (q;q)_∞^5 / (q²;q²)_∞^2
    ∑_n (-1)^n q^(n(5n+3)/2).
```

The definitions below replace `q` by `Q^3`, so the exponent on the left is
integral:

```text
Q^(k²+l²+r²+3rs+s²+3r+3s+1).
```

The right-hand side becomes

```text
- (Q³;Q³)_∞^5 / (Q⁶;Q⁶)_∞^2
    ∑_n (-1)^n Q^(3n(5n+3)/2).
```

The final theorem is not asserted here; these definitions make the exact
formal-power-series proposition available without introducing any proof hole.
-/



























/-! ### `thetaOp` bridge for arithmetic-progression products

This is the Chapter 10 analogue of the Lambert-to-product bridge used in
`Chapter15_WronskianBridge`: the logarithmic theta derivative of
`(q^r;q^m)_∞` is the negative AP divisor-sigma series.
-/

noncomputable def divisorGeomPSLocal (R : Type*) [CommRing R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n ∧ 0 < n then (1 : R) else 0

@[simp] theorem coeff_divisorGeomPSLocal (R : Type*) [CommRing R] (d n : ℕ) :
    (divisorGeomPSLocal R d).coeff n = if d ∣ n ∧ 0 < n then (1 : R) else 0 := by
  simp [divisorGeomPSLocal]

private theorem coeff_X_pow_mul_eq_zero_of_lt_local (R : Type*) [CommRing R]
    (G : R⟦X⟧) {d n : ℕ} (hnd : n < d) :
    (PowerSeries.X ^ d * G).coeff n = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [PowerSeries.coeff_X_pow]
  split_ifs with hx1
  · have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    omega
  · simp

private theorem coeff_X_pow_mul_cases_local (R : Type*) [CommRing R]
    (G : R⟦X⟧) (d n : ℕ) :
    (PowerSeries.X ^ d * G).coeff n = if d ≤ n then G.coeff (n - d) else 0 := by
  by_cases hdn : d ≤ n
  · have h := PowerSeries.coeff_X_pow_mul G d (n - d)
    rw [if_pos hdn]
    simpa [Nat.sub_add_cancel hdn, Nat.add_comm] using h
  · rw [if_neg hdn]
    exact coeff_X_pow_mul_eq_zero_of_lt_local R G (Nat.lt_of_not_ge hdn)

theorem one_sub_X_pow_mul_divisorGeomPSLocal
    (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    ((1 : R⟦X⟧) - PowerSeries.X ^ d) * divisorGeomPSLocal R d =
      PowerSeries.X ^ d := by
  ext n
  rw [sub_mul]
  simp only [map_sub]
  rw [coeff_X_pow_mul_cases_local R (divisorGeomPSLocal R d) d n]
  rw [PowerSeries.coeff_X_pow]
  by_cases hn0 : n = 0
  · subst n
    have hz : ¬ 0 = d := by omega
    simp [hz]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    by_cases hnd : n = d
    · subst n
      simp [hd]
    · have hlt : d < n := lt_of_le_of_ne hdn (Ne.symm hnd)
      have hn_minus_pos : 0 < n - d := Nat.sub_pos_of_lt hlt
      by_cases hdiv : d ∣ n
      · have hdiv_sub : d ∣ n - d := by
          rcases hdiv with ⟨a, ha⟩
          have ha_pos : 0 < a := by
            by_contra haz
            have ha0 : a = 0 := Nat.eq_zero_of_not_pos haz
            simp [ha0] at ha
            omega
          refine ⟨a - 1, ?_⟩
          calc
            n - d = d * a - d := by rw [ha]
            _ = d * a - d * 1 := by simp
            _ = d * (a - 1) := by rw [← Nat.mul_sub_left_distrib]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        simp [hdiv, hdiv_sub, hn_minus_pos, hnpos, hnd]
      · have hdiv_sub_false : ¬ d ∣ n - d := by
          intro hs
          apply hdiv
          rcases hs with ⟨a, ha⟩
          refine ⟨a + 1, ?_⟩
          calc
            n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
            _ = d * a + d := by rw [ha]
            _ = d * (a + 1) := by ring
        simp [hdiv, hdiv_sub_false, hn_minus_pos, hnd]
  · rw [if_neg hdn]
    have hx : ¬ (d ∣ n ∧ 0 < n) := by
      intro h
      exact hdn (Nat.le_of_dvd h.2 h.1)
    have hne : ¬ n = d := by omega
    simp [hx, hne]

theorem thetaOp_X_pow_local (R : Type*) [CommRing R] (d : ℕ) :
    thetaOp (PowerSeries.X ^ d : R⟦X⟧) =
      PowerSeries.C (d : R) * PowerSeries.X ^ d := by
  ext n
  rw [coeff_thetaOp, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_X_pow]
  split_ifs with h <;> subst_vars <;> simp

theorem thetaOp_one_sub_X_pow_local (R : Type*) [CommRing R] (d : ℕ) :
    thetaOp ((1 : R⟦X⟧) - PowerSeries.X ^ d) =
      -PowerSeries.C (d : R) * PowerSeries.X ^ d := by
  rw [thetaOp_sub, thetaOp_one, thetaOp_X_pow_local]
  ring

noncomputable def qPochAPFinitePS (R : Type*) [CommRing R]
    (r m N : ℕ) : R⟦X⟧ :=
  ∏ n ∈ Finset.range N, apFactorPS R r m n

noncomputable def apDivisorSigmaFinitePS (R : Type*) [CommRing R]
    (r m N : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range N,
      if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0

noncomputable def apDivisorSigmaPS (R : Type*) [CommRing R]
    (r m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1),
      if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0

@[simp] theorem coeff_apDivisorSigmaFinitePS (R : Type*) [CommRing R]
    (r m N n : ℕ) :
    (apDivisorSigmaFinitePS R r m N).coeff n =
      ∑ k ∈ Finset.range N,
        if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0 := by
  simp [apDivisorSigmaFinitePS]

@[simp] theorem coeff_apDivisorSigmaPS (R : Type*) [CommRing R]
    (r m n : ℕ) :
    (apDivisorSigmaPS R r m).coeff n =
      ∑ k ∈ Finset.range (n + 1),
        if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0 := by
  simp [apDivisorSigmaPS]

@[simp] theorem coeff_zero_apDivisorSigmaPS (R : Type*) [CommRing R] (r m : ℕ) :
    (apDivisorSigmaPS R r m).coeff 0 = 0 := by
  simp [apDivisorSigmaPS]

@[simp] theorem constantCoeff_apDivisorSigmaPS (R : Type*) [CommRing R] (r m : ℕ) :
    PowerSeries.constantCoeff (apDivisorSigmaPS R r m) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_apDivisorSigmaPS R r m

theorem qPochAPFinitePS_succ (R : Type*) [CommRing R] (r m N : ℕ) :
    qPochAPFinitePS R r m (N + 1) =
      qPochAPFinitePS R r m N * apFactorPS R r m N := by
  simp [qPochAPFinitePS, Finset.prod_range_succ]

theorem apDivisorSigmaFinitePS_succ (R : Type*) [CommRing R] (r m N : ℕ) :
    apDivisorSigmaFinitePS R r m (N + 1) =
      apDivisorSigmaFinitePS R r m N +
        PowerSeries.C (((r + m * N : ℕ) : R)) *
          divisorGeomPSLocal R (r + m * N) := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, coeff_apDivisorSigmaFinitePS,
    coeff_apDivisorSigmaFinitePS,
    coeff_divisorGeomPSLocal]
  rw [Finset.sum_range_succ]
  by_cases h : r + m * N ∣ n ∧ 0 < n <;> simp [h]

theorem thetaOp_qPochAPFinitePS (R : Type*) [CommRing R]
    {r m : ℕ} (hr : 0 < r) (N : ℕ) :
    thetaOp (qPochAPFinitePS R r m N) =
      -qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N := by
  induction N with
  | zero =>
      have hzero : apDivisorSigmaFinitePS R r m 0 = 0 := by
        ext n
        simp [apDivisorSigmaFinitePS]
      simp [qPochAPFinitePS, hzero]
  | succ N ih =>
      rw [qPochAPFinitePS_succ, apDivisorSigmaFinitePS_succ]
      rw [thetaOp_mul, apFactorPS, thetaOp_one_sub_X_pow_local, ih]
      have hdpos : 0 < r + m * N := by omega
      have hgeom :=
        one_sub_X_pow_mul_divisorGeomPSLocal R (d := r + m * N) hdpos
      calc
        (qPochAPFinitePS R r m N *
              (-C ↑(r + m * N) * X ^ (r + m * N)) +
            apFactorPS R r m N *
              (-qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N))
            =
          -qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N *
              apFactorPS R r m N -
            qPochAPFinitePS R r m N * (C ↑(r + m * N) * X ^ (r + m * N)) := by
            ring
        _ =
          -qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N *
              apFactorPS R r m N -
            qPochAPFinitePS R r m N *
              (C ↑(r + m * N) *
                (apFactorPS R r m N *
                  divisorGeomPSLocal R (r + m * N))) := by
            rw [apFactorPS, hgeom]
        _ =
          -(qPochAPFinitePS R r m N * apFactorPS R r m N) *
            (apDivisorSigmaFinitePS R r m N +
              C ↑(r + m * N) *
                divisorGeomPSLocal R (r + m * N)) := by
            ring

theorem qPochAPFinitePS_coeff_stable
    (R : Type*) [CommRing R] (r m k N : ℕ) (hk : k < r + m * N) :
    (qPochAPFinitePS R r m (N + 1)).coeff k =
      (qPochAPFinitePS R r m N).coeff k := by
  rw [qPochAPFinitePS_succ]
  exact coeff_mul_apFactorPS_eq_of_lt R (qPochAPFinitePS R r m N) k r m N hk

theorem qPochAPFinitePS_coeff_eq_of_le
    (R : Type*) [CommRing R] {r m k N M : ℕ}
    (hk : k < r + m * N) (hNM : N ≤ M) :
    (qPochAPFinitePS R r m M).coeff k =
      (qPochAPFinitePS R r m N).coeff k := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hNM ih =>
      have hmono : m * N ≤ m * M := Nat.mul_le_mul_left m hNM
      rw [qPochAPFinitePS_coeff_stable R r m k M (by omega), ih]

theorem coeff_qPochAPPS_eq_qPochAPFinitePS_rat
    (r m k : ℕ) (hr : 0 < r) (hm : 0 < m) :
    (qPochAPPS ℚ r m).coeff k =
      (qPochAPFinitePS ℚ r m (k + 1)).coeff k := by
  have h_tendsto : Tendsto
      (fun N : ℕ => qPochAPFinitePS ℚ r m N) atTop
      (𝓝 (qPochAPPS ℚ r m)) := by
    simpa [qPochAPFinitePS] using tendsto_qPochAPPS_partial ℚ r m hm
  have h_coeff_tendsto : Tendsto
      (fun N : ℕ => (qPochAPFinitePS ℚ r m N).coeff k) atTop
      (𝓝 ((qPochAPPS ℚ r m).coeff k)) :=
    ((PowerSeries.WithPiTopology.continuous_coeff ℚ k).tendsto _).comp h_tendsto
  have h_const_tendsto : Tendsto
      (fun N : ℕ => (qPochAPFinitePS ℚ r m N).coeff k) atTop
      (𝓝 ((qPochAPFinitePS ℚ r m (k + 1)).coeff k)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨k + 1, fun N hN => ?_⟩
    have hk : k < r + m * (k + 1) := by
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
      have hle : k + 1 ≤ m * (k + 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right (k + 1) hm1
      omega
    exact (qPochAPFinitePS_coeff_eq_of_le ℚ
      (r := r) (m := m) (k := k) (N := k + 1) (M := N) hk hN).symm
  exact tendsto_nhds_unique h_coeff_tendsto h_const_tendsto

theorem coeff_apDivisorSigmaFinitePS_eq_apDivisorSigmaPS
    (R : Type*) [CommRing R] (r m n N : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hN : n + 1 ≤ N) :
    (apDivisorSigmaFinitePS R r m N).coeff n =
      (apDivisorSigmaPS R r m).coeff n := by
  rw [coeff_apDivisorSigmaFinitePS, coeff_apDivisorSigmaPS]
  rw [← Finset.sum_range_add_sum_Ico
    (fun k => if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0) hN]
  have htail : (∑ k ∈ Finset.Ico (n + 1) N,
      (if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hgt : n < r + m * k := by
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
      have hk_le : k ≤ m * k := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right k hm1
      omega
    have hnot : ¬ (r + m * k ∣ n ∧ 0 < n) := by
      intro h
      exact Nat.not_lt_of_ge (Nat.le_of_dvd h.2 h.1) hgt
    simp [hnot]
  rw [htail, add_zero]

theorem thetaOp_qPochAPPS_rat (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    thetaOp (qPochAPPS ℚ r m) =
      -qPochAPPS ℚ r m * apDivisorSigmaPS ℚ r m := by
  ext n
  let N := n + 1
  have hcoeff_q := coeff_qPochAPPS_eq_qPochAPFinitePS_rat r m n hr hm
  have htheta :
      (thetaOp (qPochAPPS ℚ r m)).coeff n =
        (thetaOp (qPochAPFinitePS ℚ r m N)).coeff n := by
    rw [coeff_thetaOp, coeff_thetaOp, hcoeff_q]
  have hfin := congrArg (fun f : ℚ⟦X⟧ => f.coeff n)
    (thetaOp_qPochAPFinitePS ℚ (r := r) (m := m) hr N)
  have hfin' :
      (thetaOp (qPochAPFinitePS ℚ r m N)).coeff n =
        (-qPochAPFinitePS ℚ r m N *
          apDivisorSigmaFinitePS ℚ r m N).coeff n := by
    simpa using hfin
  rw [htheta, hfin']
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_neg, map_neg]
  have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ n := by omega
  have hp2N : p.2 + 1 ≤ N := by omega
  have hp1N : p.1 + 1 ≤ N := by omega
  have hq_stable :
      (qPochAPFinitePS ℚ r m N).coeff p.1 =
        (qPochAPFinitePS ℚ r m (p.1 + 1)).coeff p.1 := by
    have hk : p.1 < r + m * (p.1 + 1) := by
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
      have hle : p.1 + 1 ≤ m * (p.1 + 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right (p.1 + 1) hm1
      omega
    exact qPochAPFinitePS_coeff_eq_of_le ℚ (r := r) (m := m) (k := p.1)
      (N := p.1 + 1) (M := N) hk hp1N
  rw [hq_stable]
  rw [← coeff_qPochAPPS_eq_qPochAPFinitePS_rat r m p.1 hr hm]
  rw [coeff_apDivisorSigmaFinitePS_eq_apDivisorSigmaPS ℚ r m p.2 N hr hm hp2N]

theorem constantCoeff_qPochAPPS_rat (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    PowerSeries.constantCoeff (qPochAPPS ℚ r m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [coeff_qPochAPPS_eq_qPochAPFinitePS_rat r m 0 hr hm]
  simp [qPochAPFinitePS, apFactorPS, hr.ne']









/-! ### Computable coefficients for Chan Eq. (10.15) RHS -/



































/-- Integer coefficient of an arithmetic-progression divisor-sigma series. -/
def apDivisorSigmaCoeffZ (r m n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : ℤ) else 0



















/-! ### Recurrence closure lemmas for the all-coefficients route -/

















@[simp] theorem coeff_zero_thetaDlog (f : ℚ⟦X⟧) :
    (thetaDlog f).coeff 0 = 0 := by
  unfold thetaDlog
  rw [PowerSeries.coeff_mul, (show Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} from rfl), Finset.sum_singleton]
  simp



























































end RNotesQseries.Pending.Ch10TenthOrder


