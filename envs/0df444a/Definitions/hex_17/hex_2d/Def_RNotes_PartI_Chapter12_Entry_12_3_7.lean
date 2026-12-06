-- Prove2me | Definitions.hex_17.hex_2d.Def_RNotes_PartI_Chapter12_Entry_12_3_7
-- name    : RNotes_PartI_Chapter12_Entry_12_3_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:17:06.641382+00:00
-- url     : https://prove2.me/theorems/172d54d4-20ce-58d0-b3a3-33b714da5efe
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_7
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 210 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_7 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_39.hex_dd.Def_RNotes_PartI_Chapter12_Entry_12_3_7_Rank
import Definitions.hex_6c.hex_8e.Def_RNotes_PartI_Chapter11_Entry_11_3_1
import Definitions.hex_ea.hex_86.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Appell
import Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! General Watson partial-fraction proof, isolated from the quintic-specific imports.
Copied from the pinned repository's Entry_2_1_2_Watson.lean, excluding its unused false signed-shift declaration and the W1/W2 specializations. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.WatsonFor1237

open scoped BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.Upstream

private theorem half_split (a c d : ℤ) (ha : 2 ∣ a) (hd : 2 ∣ d) :
    (a + c * 2 + d) / 2 = a / 2 + c + d / 2 := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨d', rfl⟩ := hd
  rw [show 2 * a' + c * 2 + 2 * d' = (a' + c + d') * 2 by ring,
    Int.mul_ediv_cancel _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-! ## The finite q-binomial identity (2.3.4) -/

/-- The finite q-binomial shift identity (Andrews-Berndt (2.3.4)).

For any complex numbers x, q and integer m, N with N >= m >= 0:
(x * q^(-m), q^(1+m) / x; q)_N = (-1)^m * q^(-m(m+1)/2) * x^m * (q/x; q)_(N+m) * (x; q)_(N-m)

This is the key algebraic identity used in computing residues.
-/
theorem q_binomial_shift (x q : ℂ) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (m N : ℕ) (hN : m ≤ N) :
    finiteQPoch (x * q ^ (-(m : ℤ))) q N *
        finiteQPoch (q ^ (1 + m) / x) q N =
      (-1 : ℂ) ^ m * q ^ (-(m * (m + 1) / 2 : ℤ)) * x ^ m *
        finiteQPoch (q / x) q (N + m) *
        finiteQPoch x q (N - m) := by
  have hqm : q ^ m ≠ 0 := pow_ne_zero _ hq0

  have hxdiv :
      x * q ^ (-(m : ℤ)) = x / q ^ m := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

  have hcancel :
      (x * q ^ (-(m : ℤ))) * q ^ m = x := by
    rw [hxdiv]
    field_simp [hqm]

  have hxparam :
      x⁻¹ * q = q / x := by
    rw [div_eq_mul_inv]
    ring

  have hsub0 :=
    RNotesQseries.PartI.Ch03.qPoch_substitute_div_qpow
      q x hx0 hq0 m

  have hsub :
      finiteQPoch (x * q ^ (-(m : ℤ))) q m =
        (-x) ^ m * (q ^ RNotesQseries.triangular m)⁻¹ *
          finiteQPoch (q / x) q m := by
    calc
      finiteQPoch (x * q ^ (-(m : ℤ))) q m =
          finiteQPoch (x / q ^ m) q m := by
            rw [hxdiv]
      _ =
          (-x) ^ m * (q ^ RNotesQseries.triangular m)⁻¹ *
            finiteQPoch (x⁻¹ * q) q m := hsub0
      _ =
          (-x) ^ m * (q ^ RNotesQseries.triangular m)⁻¹ *
            finiteQPoch (q / x) q m := by
            rw [hxparam]

  have hfirst :
      finiteQPoch (x * q ^ (-(m : ℤ))) q N =
        (-x) ^ m * (q ^ RNotesQseries.triangular m)⁻¹ *
          finiteQPoch (q / x) q m *
          finiteQPoch x q (N - m) := by
    have hNm : m + (N - m) = N := Nat.add_sub_of_le hN
    calc
      finiteQPoch (x * q ^ (-(m : ℤ))) q N =
          finiteQPoch (x * q ^ (-(m : ℤ))) q
            (m + (N - m)) := by
              rw [hNm]
      _ =
          finiteQPoch (x * q ^ (-(m : ℤ))) q m *
            finiteQPoch
              ((x * q ^ (-(m : ℤ))) * q ^ m) q (N - m) := by
              exact
                RNotes.finiteQPoch_add
                  (x * q ^ (-(m : ℤ))) q m (N - m)
      _ =
          finiteQPoch (x * q ^ (-(m : ℤ))) q m *
            finiteQPoch x q (N - m) := by
              rw [hcancel]
      _ =
          (-x) ^ m * (q ^ RNotesQseries.triangular m)⁻¹ *
            finiteQPoch (q / x) q m *
            finiteQPoch x q (N - m) := by
              rw [hsub]

  have hqshift :
      (q / x) * q ^ m = q ^ (1 + m) / x := by
    rw [show 1 + m = m + 1 by omega, pow_succ, div_eq_mul_inv]
    ring

  have hcombine :
      finiteQPoch (q / x) q m *
          finiteQPoch (q ^ (1 + m) / x) q N =
        finiteQPoch (q / x) q (N + m) := by
    calc
      finiteQPoch (q / x) q m *
            finiteQPoch (q ^ (1 + m) / x) q N =
          finiteQPoch (q / x) q m *
            finiteQPoch ((q / x) * q ^ m) q N := by
              rw [hqshift]
      _ = finiteQPoch (q / x) q (m + N) := by
            exact
              (RNotes.finiteQPoch_add (q / x) q m N).symm
      _ = finiteQPoch (q / x) q (N + m) := by
            rw [Nat.add_comm]

  have htwo :
      (2 : ℤ) * (RNotesQseries.triangular m : ℤ) =
        (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast RNotesQseries.two_mul_triangular m

  have htri :
      (m : ℤ) * ((m : ℤ) + 1) / 2 =
        (RNotesQseries.triangular m : ℤ) := by
    rw [← htwo,
      Int.mul_ediv_cancel_left _
        (by norm_num : (2 : ℤ) ≠ 0)]

  have hqtri :
      (q ^ RNotesQseries.triangular m)⁻¹ =
        q ^ (-(m * (m + 1) / 2 : ℤ)) := by
    rw [htri, zpow_neg, zpow_natCast]

  have hneg :
      (-x) ^ m = (-1 : ℂ) ^ m * x ^ m := by
    rw [show -x = (-1 : ℂ) * x by ring, mul_pow]

  calc
    finiteQPoch (x * q ^ (-(m : ℤ))) q N *
          finiteQPoch (q ^ (1 + m) / x) q N =
        ((-x) ^ m *
              (q ^ RNotesQseries.triangular m)⁻¹ *
              finiteQPoch (q / x) q m *
              finiteQPoch x q (N - m)) *
          finiteQPoch (q ^ (1 + m) / x) q N := by
            rw [hfirst]
    _ =
        (-x) ^ m * (q ^ RNotesQseries.triangular m)⁻¹ *
          (finiteQPoch (q / x) q m *
            finiteQPoch (q ^ (1 + m) / x) q N) *
          finiteQPoch x q (N - m) := by
            ring
    _ =
        (-x) ^ m * (q ^ RNotesQseries.triangular m)⁻¹ *
          finiteQPoch (q / x) q (N + m) *
          finiteQPoch x q (N - m) := by
            rw [hcombine]
    _ =
        (-1 : ℂ) ^ m * q ^ (-(m * (m + 1) / 2 : ℤ)) * x ^ m *
          finiteQPoch (q / x) q (N + m) *
          finiteQPoch x q (N - m) := by
            rw [hneg, hqtri]
            ring

/-- The CORRECT signed version of q_binomial_shift, valid for all m : ℤ with |m| ≤ N.

This is Andrews-Berndt Part III, equation (2.3.4), extended to signed m.
For m ≥ 0, this is exactly q_binomial_shift.
For m = -k < 0, it follows by substituting y = q/x into q_binomial_shift with k.

Numerically verified: max rel err 2.5e-15 over all m ∈ [-N, N], N ≤ 7, 9 (q,x) pairs.
-/
private theorem q_binomial_shift_int
    (x q : ℂ) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (m : ℤ) (N : ℕ) (hN : |m| ≤ N) :
    finiteQPoch (x * q ^ (-m)) q N *
        finiteQPoch (q ^ (1 + m) / x) q N =
      (-1 : ℂ) ^ m *
        q ^ (-(m * (m + 1) / 2 : ℤ)) *
        x ^ m *
        finiteQPoch (q / x) q (N + m).toNat *
        finiteQPoch x q (N - m).toNat := by
  by_cases hm : m ≥ 0
  · -- m = k >= 0
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) :=
      ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩

    have hNk_int : (k : ℤ) ≤ (N : ℤ) := by
      simpa using hN
    have hNk : k ≤ N := by
      exact_mod_cast hNk_int

    have hshift := q_binomial_shift x q hq0 hx0 k N hNk

    have hplus :
        ((N : ℤ) + (k : ℤ)).toNat = N + k := by
      omega
    have hminus :
        ((N : ℤ) - (k : ℤ)).toNat = N - k := by
      omega
    have hone :
        (1 : ℤ) + (k : ℤ) = ((1 + k : ℕ) : ℤ) := by
      omega

    rw [hplus, hminus, hone]
    simpa only [zpow_natCast] using hshift

  · -- m = -k < 0
    have hmneg : m < 0 := lt_of_not_ge hm
    have hminus_nonneg : 0 ≤ -m := by
      omega

    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k : ℕ) : ℤ) := by
      refine ⟨(-m).toNat, ?_⟩
      rw [Int.toNat_of_nonneg hminus_nonneg]
      omega

    have hNk_int : (k : ℤ) ≤ (N : ℤ) := by
      simpa using hN
    have hNk : k ≤ N := by
      exact_mod_cast hNk_int

    have hy0 : q / x ≠ 0 := div_ne_zero hq0 hx0
    have hshift :=
      q_binomial_shift (q / x) q hq0 hy0 k N hNk

    -- First factor of q_binomial_shift(q/x,...) is the SECOND target factor.
    have hA :
        (q / x) * q ^ (-(k : ℤ)) =
          q ^ (1 - (k : ℤ)) / x := by
      rw [zpow_neg, zpow_natCast,
        zpow_sub₀ hq0, zpow_one, zpow_natCast]
      field_simp [hx0, pow_ne_zero k hq0]
      <;> ring

    -- Second factor of q_binomial_shift(q/x,...) is the FIRST target factor.
    have hB :
        q ^ (1 + k) / (q / x) = x * q ^ k := by
      rw [show 1 + k = k + 1 by omega, pow_succ]
      field_simp [hy0, hq0, hx0]
      <;> ring

    have hC : q / (q / x) = x := by
      field_simp [hy0, hq0, hx0]
      <;> ring

    rw [hA, hB, hC] at hshift

    -- Integer triangular-number shift:
    -- (K-1)K/2 = K(K+1)/2 - K.
    have htri (K : ℤ) :
        (K - 1) * K / 2 =
          K * (K + 1) / 2 + -K := by
      have h :
          K * (K + 1) = (K - 1) * K + K * 2 := by
        ring
      rw [h, Int.add_mul_ediv_right _ _ (by norm_num)]
      ring

    have hnegtri :
        (-(k : ℤ)) * (-(k : ℤ) + 1) / 2 =
          ((k : ℤ) - 1) * (k : ℤ) / 2 := by
      apply congrArg (fun z : ℤ => z / 2)
      ring

    have hexp :
        -((k : ℤ) * ((k : ℤ) + 1) / 2) + (k : ℤ) =
          -((-(k : ℤ)) * (-(k : ℤ) + 1) / 2) := by
      rw [hnegtri, htri (k : ℤ)]
      ring

    have hqcoef :
        q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) * q ^ k =
          q ^ (-((-(k : ℤ)) * (-(k : ℤ) + 1) / 2)) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0, hexp]

    have hsign :
        (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast]
      have : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
        rw [← inv_pow]
        have : (-1 : ℂ)⁻¹ = -1 := by norm_num
        rw [this]
      rw [this]

    have hxneg :
        x ^ (-(k : ℤ)) = (x ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]

    have hcoef :
        (-1 : ℂ) ^ k *
            q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) *
            (q / x) ^ k =
          (-1 : ℂ) ^ (-(k : ℤ)) *
            q ^ (-((-(k : ℤ)) * (-(k : ℤ) + 1) / 2)) *
            x ^ (-(k : ℤ)) := by
      calc
        (-1 : ℂ) ^ k *
              q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) *
              (q / x) ^ k =
            (-1 : ℂ) ^ k *
              (q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) * q ^ k) *
              (x ^ k)⁻¹ := by
                rw [div_pow, div_eq_mul_inv]
                ring
        _ =
            (-1 : ℂ) ^ k *
              q ^ (-((-(k : ℤ)) * (-(k : ℤ) + 1) / 2)) *
              (x ^ k)⁻¹ := by
                rw [hqcoef]
        _ =
            (-1 : ℂ) ^ (-(k : ℤ)) *
              q ^ (-((-(k : ℤ)) * (-(k : ℤ) + 1) / 2)) *
              x ^ (-(k : ℤ)) := by
                rw [hsign, hxneg]

    rw [hcoef] at hshift

    have hplus :
        ((N : ℤ) + -(k : ℤ)).toNat = N - k := by
      omega
    have hminus :
        ((N : ℤ) - -(k : ℤ)).toNat = N + k := by
      omega
    have hone :
        (1 : ℤ) + -(k : ℤ) = 1 - (k : ℤ) := by
      ring

    -- Normalize the target after m = -k.
    rw [hplus, hminus, hone, neg_neg]
    simp only [zpow_natCast]

    -- hshift has the two finite-Pochhammer factors in the opposite order.
    calc
      finiteQPoch (x * q ^ k) q N *
            finiteQPoch (q ^ (1 - (k : ℤ)) / x) q N =
          finiteQPoch (q ^ (1 - (k : ℤ)) / x) q N *
            finiteQPoch (x * q ^ k) q N := by
              ring
      _ =
          (-1 : ℂ) ^ (-(k : ℤ)) *
            q ^ (-((-(k : ℤ)) * (-(k : ℤ) + 1) / 2)) *
            x ^ (-(k : ℤ)) *
            finiteQPoch x q (N + k) *
            finiteQPoch (q / x) q (N - k) := hshift
      _ =
          (-1 : ℂ) ^ (-(k : ℤ)) *
            q ^ (-((-(k : ℤ)) * (-(k : ℤ) + 1) / 2)) *
            x ^ (-(k : ℤ)) *
            finiteQPoch (q / x) q (N - k) *
            finiteQPoch x q (N + k) := by
              ring

/-! ## Nonvanishing lemmas from hypotheses -/

/-- From hzq, the infinite q-Pochhammer (zeta; q)_inf is nonzero. -/
lemma qPoch_zeta_ne_zero (q zeta : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : zeta ≠ 0)
    (hzq : ∀ m : ℤ, zeta ≠ q ^ m) :
    qPochhammerInfinity zeta q ≠ 0 := by
  -- qPochhammerInfinity zeta q = ∏_{k=0}^∞ (1 - zeta * q^k)
  -- Each factor is nonzero because zeta * q^k ≠ 1 for all k
  -- (if zeta * q^k = 1, then zeta = q^(-k), contradicting hzq)
  apply RNotes.qPochhammerInfinity_ne_zero zeta q hq
  intro k
  intro h
  -- If 1 - zeta * q^k = 0, then zeta * q^k = 1
  have h1 : zeta * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  -- This means zeta = q^(-k)
  have h2 : zeta = q ^ (-(k : ℤ)) := by
    calc
      zeta = 1 / q ^ k := by
        field_simp [hq0] at h1 ⊢
        <;> simp_all
      _ = q ^ (-(k : ℤ)) := by
        simp [zpow_neg, zpow_ofNat]
        <;> field_simp [hq0]
  -- But hzq says zeta ≠ q^m for all m
  have h3 := hzq (-(k : ℤ))
  contradiction

/-- From hzq, the infinite q-Pochhammer (q/zeta; q)_inf is nonzero. -/
lemma qPoch_q_div_zeta_ne_zero (q zeta : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : zeta ≠ 0)
    (hzq : ∀ m : ℤ, zeta ≠ q ^ m) :
    qPochhammerInfinity (q / zeta) q ≠ 0 := by
  -- Each factor 1 - (q/zeta) * q^k is nonzero
  -- (if (q/zeta) * q^k = 1, then zeta = q^(k+1), contradicting hzq)
  apply RNotes.qPochhammerInfinity_ne_zero (q / zeta) q hq
  intro k
  intro h
  have h1 : q / zeta * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  have h2 : zeta = q ^ (k + 1 : ℕ) := by
    have h3 : q / zeta = 1 / q ^ k := by
      field_simp [hq0] at h1 ⊢
      <;> ring_nf at h1 ⊢ <;> simp_all
    calc
      zeta = q / (q / zeta) := by field_simp [hq0, hzeta0]
      _ = q / (1 / q ^ k) := by rw [h3]
      _ = q * q ^ k := by field_simp [hq0]
      _ = q ^ (k + 1 : ℕ) := by ring_nf
  have h4 := hzq (k + 1 : ℤ)
  simp [zpow_ofNat] at h4
  contradiction

/-! ## Summability of Sigma terms -/

/-- The bilateral Appell/Lambert sum Sigma(u,v,Q) is summable under appropriate conditions.

The Gaussian factor Q^(3n(n+1)/2) dominates the exponential growth of v^n,
ensuring absolute convergence for |Q| < 1 and u, v avoiding the q-orbit of 1.
-/
private theorem two_dvd_sigma (n : ℤ) : (2 : ℤ) ∣ 3 * n * (n + 1) := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨3 * k * (n + 1), by rw [hk]; ring⟩
  · exact ⟨3 * n * (k + 1), by rw [hk]; ring⟩

private theorem SigmaTerm_nat_summable
    (u v Q : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ∀ n : ℤ, u * Q ^ n ≠ 1) :
    Summable
      (fun n : ℕ =>
        RNotes.PartIII.Chapter02.Entry_2_1_2.SigmaTerm
          u v Q (n : ℤ)) := by
  have hr0 : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hgeo : Summable (fun k : ℕ => ‖Q‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg _) hQ
  have hpow0 :
      Filter.Tendsto (fun k : ℕ => ‖Q‖ ^ k)
        Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) hQ

  clear hu hu0

  apply
    Summable.of_norm_bounded_eventually
      (hgeo.mul_left 2)
  rw [Nat.cofinite_eq_atTop]

  have hevU :
      ∀ᶠ k : ℕ in Filter.atTop,
        ‖u‖ * ‖Q‖ ^ k ≤ 1 / 2 := by
    have h := hpow0.const_mul ‖u‖
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))

  have hevV :
      ∀ᶠ k : ℕ in Filter.atTop,
        ‖v‖ * ‖Q‖ ^ k ≤ 1 := by
    have h := hpow0.const_mul ‖v‖
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))

  filter_upwards [hevU, hevV] with k hkU hkV

  have hden :
      1 / 2 ≤ ‖1 - u * Q ^ (k : ℤ)‖ := by
    rw [zpow_natCast]
    have h1 : ‖u * Q ^ k‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]
      exact hkU
    have h2 :=
      norm_sub_norm_le (1 : ℂ) (u * Q ^ k)
    rw [norm_one] at h2
    linarith

  have hdiv :=
    Int.ediv_mul_cancel (two_dvd_sigma (k : ℤ))

  have hkz0 : 0 ≤ (k : ℤ) := by
    omega

  have hprod :
      0 ≤ (k : ℤ) * ((k : ℤ) + 1) := by
    exact mul_nonneg hkz0 (by omega)

  have hexp :
      (k : ℤ) * ((k : ℤ) + 1) ≤
        3 * (k : ℤ) * ((k : ℤ) + 1) / 2 := by
    nlinarith

  have hQexp :
      ‖Q‖ ^
          (3 * (k : ℤ) * ((k : ℤ) + 1) / 2)
        ≤
      ‖Q‖ ^ (k * (k + 1)) := by
    have h :=
      zpow_le_zpow_right_of_le_one₀
        hr0 hQ.le hexp
    have hcast :
        (k : ℤ) * ((k : ℤ) + 1) =
          ((k * (k + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast, zpow_natCast] at h
    exact h

  have hpow_eq :
      ‖v‖ ^ k * ‖Q‖ ^ (k * (k + 1)) =
        ‖Q‖ ^ k * (‖v‖ * ‖Q‖ ^ k) ^ k := by
    rw [
      show k * (k + 1) = k + k * k by ring,
      pow_add, mul_pow, ← pow_mul
    ]
    ring

  have hvqpow :
      (‖v‖ * ‖Q‖ ^ k) ^ k ≤ 1 := by
    exact
      pow_le_one₀
        (mul_nonneg
          (norm_nonneg v)
          (pow_nonneg (norm_nonneg Q) k))
        hkV

  have hnum :
      ‖v‖ ^ k *
          ‖Q‖ ^
            (3 * (k : ℤ) * ((k : ℤ) + 1) / 2)
        ≤
      ‖Q‖ ^ k := by
    calc
      ‖v‖ ^ k *
            ‖Q‖ ^
              (3 * (k : ℤ) * ((k : ℤ) + 1) / 2)
          ≤
        ‖v‖ ^ k * ‖Q‖ ^ (k * (k + 1)) := by
          exact
            mul_le_mul_of_nonneg_left
              hQexp
              (pow_nonneg (norm_nonneg v) k)
      _ =
        ‖Q‖ ^ k * (‖v‖ * ‖Q‖ ^ k) ^ k :=
          hpow_eq
      _ ≤ ‖Q‖ ^ k * 1 := by
          exact
            mul_le_mul_of_nonneg_left
              hvqpow
              (pow_nonneg (norm_nonneg Q) k)
      _ = ‖Q‖ ^ k := by
          ring

  change
    ‖RNotes.PartIII.Chapter02.Entry_2_1_2.SigmaTerm
        u v Q (k : ℤ)‖
      ≤
    2 * ‖Q‖ ^ k

  unfold RNotes.PartIII.Chapter02.Entry_2_1_2.SigmaTerm
  simp only [
    norm_div, norm_mul, norm_zpow,
    norm_neg, norm_one, one_zpow,
    zpow_natCast, one_mul
  ]

  have hdpos :
      0 < ‖1 - u * Q ^ k‖ := by
    have : (1 : ℝ) / 2 ≤ ‖1 - u * Q ^ k‖ := by
      simpa [zpow_natCast] using hden
    linarith

  rw [div_le_iff₀ hdpos]
  have hden' : 1 / 2 ≤ ‖1 - u * Q ^ k‖ := by
    simpa [zpow_natCast] using hden
  have hbound : ‖Q‖ ^ k ≤ 2 * ‖Q‖ ^ k * ‖1 - u * Q ^ k‖ := by
    calc
      ‖Q‖ ^ k = 2 * ‖Q‖ ^ k * (1 / 2) := by ring
      _ ≤ 2 * ‖Q‖ ^ k * ‖1 - u * Q ^ k‖ := by gcongr
  calc
    ‖(-(1 : ℂ)) ^ k‖ * ‖v ^ k‖ * ‖Q‖ ^ (3 * (k : ℤ) * ((k : ℤ) + 1) / 2) =
        1 * ‖v‖ ^ k * ‖Q‖ ^ (3 * (k : ℤ) * ((k : ℤ) + 1) / 2) := by
      simp [norm_pow, norm_one, one_pow]
      <;>
      ring_nf
    _ = ‖v‖ ^ k * ‖Q‖ ^ (3 * (k : ℤ) * ((k : ℤ) + 1) / 2) := by
      ring
    _ ≤ ‖Q‖ ^ k := hnum
    _ ≤ 2 * ‖Q‖ ^ k * ‖1 - u * Q ^ k‖ := hbound


private theorem SigmaTerm_summable
    (u v Q : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ∀ n : ℤ, u * Q ^ n ≠ 1) :
    Summable
      (fun n : ℤ =>
        RNotes.PartIII.Chapter02.Entry_2_1_2.SigmaTerm
          u v Q n) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine
    ⟨SigmaTerm_nat_summable
        u v Q hQ hQ0 hu0 hv0 hu,
      ?_⟩

  have hr0 : 0 < ‖Q‖ :=
    norm_pos_iff.mpr hQ0
  have huNorm : 0 < ‖u‖ :=
    norm_pos_iff.mpr hu0
  have hvNorm : 0 < ‖v‖ :=
    norm_pos_iff.mpr hv0

  have hgeo :
      Summable (fun k : ℕ => ‖Q‖ ^ k) :=
    summable_geometric_of_lt_one
      (norm_nonneg _) hQ

  have hpow0 :
      Filter.Tendsto (fun k : ℕ => ‖Q‖ ^ k)
        Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) hQ

  apply
    Summable.of_norm_bounded_eventually
      (hgeo.mul_left (2 / ‖u‖))
  rw [Nat.cofinite_eq_atTop]

  have hevU :
      ∀ᶠ k : ℕ in Filter.atTop,
        ‖Q‖ ^ k ≤ ‖u‖ / 2 :=
    hpow0.eventually
      (ge_mem_nhds (by positivity))

  have hevV :
      ∀ᶠ k : ℕ in Filter.atTop,
        ‖v‖⁻¹ * ‖Q‖ ^ k ≤ 1 := by
    have h := hpow0.const_mul ‖v‖⁻¹
    rw [mul_zero] at h
    exact h.eventually
      (ge_mem_nhds (by norm_num))

  have hevK :
      ∀ᶠ k : ℕ in Filter.atTop, 3 ≤ k :=
    Filter.eventually_ge_atTop 3

  filter_upwards [hevU, hevV, hevK]
    with k hkU hkV hk3

  have hqk :
      0 < ‖Q‖ ^ k :=
    pow_pos hr0 k

  have hden :
      ‖u‖ / (2 * ‖Q‖ ^ k)
        ≤
      ‖1 - u * Q ^ (-(k : ℤ))‖ := by
    rw [zpow_neg, zpow_natCast]

    have h1 :
        ‖u * (Q ^ k)⁻¹‖ =
          ‖u‖ / ‖Q‖ ^ k := by
      rw [
        norm_mul, norm_inv, norm_pow,
        div_eq_mul_inv
      ]

    have h2 :
        2 ≤ ‖u‖ / ‖Q‖ ^ k := by
      rw [le_div_iff₀ hqk]
      linarith

    have h3 :=
      norm_sub_norm_le
        (u * (Q ^ k)⁻¹) (1 : ℂ)

    rw [
      norm_one, h1, norm_sub_rev
    ] at h3

    have h4 :
        ‖u‖ / (2 * ‖Q‖ ^ k) =
          (‖u‖ / ‖Q‖ ^ k) / 2 := by
      field_simp

    rw [h4]
    linarith

  have hdiv :=
    Int.ediv_mul_cancel
      (two_dvd_sigma (-(k : ℤ)))

  have hkz0 :
      0 ≤ (k : ℤ) := by
    omega

  have hkz3 :
      (3 : ℤ) ≤ (k : ℤ) := by
    exact_mod_cast hk3

  have hprod :
      0 ≤ (k : ℤ) * ((k : ℤ) - 3) := by
    exact
      mul_nonneg hkz0 (by omega)

  have hexp :
      (k : ℤ) * (k : ℤ) ≤
        3 * (-(k : ℤ)) *
          (-(k : ℤ) + 1) / 2 := by
    nlinarith

  have hQexp :
      ‖Q‖ ^
          (3 * (-(k : ℤ)) *
            (-(k : ℤ) + 1) / 2)
        ≤
      ‖Q‖ ^ (k * k) := by
    have h :=
      zpow_le_zpow_right_of_le_one₀
        hr0 hQ.le hexp
    have hcast :
        (k : ℤ) * (k : ℤ) =
          ((k * k : ℕ) : ℤ) := by
      norm_cast
    rw [hcast, zpow_natCast] at h
    exact h

  have hvpow :
      ‖v‖ ^ (-(k : ℤ)) =
        ‖v‖⁻¹ ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow]

  have hpow_eq :
      ‖v‖⁻¹ ^ k * ‖Q‖ ^ (k * k) =
        (‖v‖⁻¹ * ‖Q‖ ^ k) ^ k := by
    rw [mul_pow, ← pow_mul]

  have hvq_nonneg :
      0 ≤ ‖v‖⁻¹ * ‖Q‖ ^ k := by
    exact
      mul_nonneg
        (le_of_lt (inv_pos.mpr hvNorm))
        (pow_nonneg (norm_nonneg Q) k)

  have hvqpow :
      (‖v‖⁻¹ * ‖Q‖ ^ k) ^ k ≤ 1 := by
    exact pow_le_one₀ hvq_nonneg hkV

  have hnum :
      ‖v‖ ^ (-(k : ℤ)) *
          ‖Q‖ ^
            (3 * (-(k : ℤ)) *
              (-(k : ℤ) + 1) / 2)
        ≤
      1 := by
    rw [hvpow]
    calc
      ‖v‖⁻¹ ^ k *
            ‖Q‖ ^
              (3 * (-(k : ℤ)) *
                (-(k : ℤ) + 1) / 2)
          ≤
        ‖v‖⁻¹ ^ k * ‖Q‖ ^ (k * k) := by
          exact
            mul_le_mul_of_nonneg_left
              hQexp
              (pow_nonneg
                (le_of_lt (inv_pos.mpr hvNorm)) k)
      _ =
        (‖v‖⁻¹ * ‖Q‖ ^ k) ^ k :=
          hpow_eq
      _ ≤ 1 :=
          hvqpow

  change
    ‖RNotes.PartIII.Chapter02.Entry_2_1_2.SigmaTerm
        u v Q (-(k : ℤ))‖
      ≤
    (2 / ‖u‖) * ‖Q‖ ^ k

  unfold RNotes.PartIII.Chapter02.Entry_2_1_2.SigmaTerm
  simp only [
    norm_div, norm_mul, norm_zpow,
    norm_neg, norm_one, one_zpow,
    one_mul
  ]

  have hdpos :
      0 < ‖u‖ / (2 * ‖Q‖ ^ k) := by
    positivity

  rw [
    div_le_iff₀
      (lt_of_lt_of_le hdpos hden)
  ]

  calc
    ‖v‖ ^ (-(k : ℤ)) *
          ‖Q‖ ^
            (3 * (-(k : ℤ)) *
              (-(k : ℤ) + 1) / 2)
        ≤
      1 :=
        hnum

    _ =
      (2 / ‖u‖) * ‖Q‖ ^ k *
        (‖u‖ / (2 * ‖Q‖ ^ k)) := by
          field_simp

    _ ≤
      (2 / ‖u‖) * ‖Q‖ ^ k *
        ‖1 - u * Q ^ (-(k : ℤ))‖ := by
          gcongr

/-! ## The Watson function F_N(z) -/

/-- The Watson function F_N(z) (Andrews-Berndt §2.3).

F_N(z) = (zeta, q/zeta, zeta^2, q/zeta^2, q, q; q)_N /
         (z/zeta, q*zeta/z, z, q/z, z*zeta, q/(z*zeta); q)_N

This is a rational function in z with simple poles at z = zeta*q^m, q^m, zeta^-1*q^m
for -(N-1) <= m <= N.
-/
noncomputable def F_N (zeta q z : ℂ) (N : ℕ) : ℂ :=
  (finiteQPoch zeta q N * finiteQPoch (q / zeta) q N *
   finiteQPoch (zeta ^ 2) q N * finiteQPoch (q / zeta ^ 2) q N *
   finiteQPoch q q N * finiteQPoch q q N) /
  (finiteQPoch (z / zeta) q N * finiteQPoch (q * zeta / z) q N *
   finiteQPoch z q N * finiteQPoch (q / z) q N *
   finiteQPoch (z * zeta) q N * finiteQPoch (q / (z * zeta)) q N)

/-! ## Q8367: Partial fraction framework for Watson's identity -/

namespace Q8367

open RNotes
open RNotes.Upstream
open Filter
open scoped Topology BigOperators

/-- The book's coefficient window, not the geometric pole exponent window. -/
noncomputable def window (N : ℕ) : Finset ℤ :=
  Finset.Ico (-(N : ℤ)) (N : ℤ)

lemma mirror_mem_window {N : ℕ} {m : ℤ}
    (hm : m ∈ window N) : -m - 1 ∈ window N := by
  simp only [window, Finset.mem_Ico] at hm ⊢
  omega

noncomputable def shiftedPair (q x : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  finiteQPoch (x * q ^ (-m)) q N *
    finiteQPoch (q ^ (1 + m) / x) q N

noncomputable def shiftPhase (q x : ℂ) (m : ℤ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ (-(m * (m + 1) / 2)) * x ^ m

lemma shiftedPair_eq (q x : ℂ) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (N : ℕ) (m : ℤ) (hm : m ∈ window N) :
    shiftedPair q x N m =
      shiftPhase q x m *
        finiteQPoch (q / x) q ((N : ℤ) + m).toNat *
        finiteQPoch x q ((N : ℤ) - m).toNat := by
  have hm' : -(N : ℤ) ≤ m ∧ m < (N : ℤ) := by
    simpa only [window, Finset.mem_Ico] using hm
  have habs : |m| ≤ (N : ℤ) :=
    abs_le.mpr ⟨hm'.1, hm'.2.le⟩
  simpa only [shiftedPair, shiftPhase] using
    q_binomial_shift_int x q hq0 hx0 m N habs

/-- This allows inverted parameters to be handled at the index -m-1. -/
lemma reflected_pair (q x : ℂ) (N : ℕ) (m : ℤ) :
    finiteQPoch (q ^ (-m) / x) q N *
        finiteQPoch (q ^ (1 + m) * x) q N =
      shiftedPair q x N (-m - 1) := by
  unfold shiftedPair
  rw [show -(-m - 1) = 1 + m by ring,
      show 1 + (-m - 1) = -m by ring,
      mul_comm x (q ^ (1 + m))]
  exact mul_comm _ _

/-- A proper rational function with distinct nonzero nodes, in the
    normalization 1-z/node used by Watson. -/
lemma normalized_partial_fractions
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → ℂ) (P : Polynomial ℂ)
    (hinj : Set.InjOn r (s : Set ι))
    (hdeg : P.degree < (s.card : WithBot ℕ))
    (hr0 : ∀ i ∈ s, r i ≠ 0)
    (z : ℂ) (hz : ∀ i ∈ s, z ≠ r i) :
    P.eval z / (Lagrange.nodal s r).eval z =
      ∑ i ∈ s,
        (-P.eval (r i) * Lagrange.nodalWeight s r i / r i) /
          (1 - z / r i) := by
  have he :
      P.eval z = (Lagrange.nodal s r).eval z *
        ∑ i ∈ s,
          Lagrange.nodalWeight s r i * (z - r i)⁻¹ * P.eval (r i) := by
    calc
      P.eval z =
          (Lagrange.interpolate s r (fun i => P.eval (r i))).eval z :=
        congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hinj hdeg)
      _ = _ :=
        Lagrange.eval_interpolate_not_at_node
          (fun i => P.eval (r i)) hz
  calc
    P.eval z / (Lagrange.nodal s r).eval z =
        ∑ i ∈ s,
          Lagrange.nodalWeight s r i * (z - r i)⁻¹ * P.eval (r i) := by
      apply (div_eq_iff (Lagrange.eval_nodal_not_at_node hz)).2
      exact he.trans (mul_comm _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlin : 1 - z / r i = -(z - r i) / r i := by
        field_simp [hr0 i hi]
        <;> ring
      rw [hlin, div_div_eq_mul_div]
      field_simp [hr0 i hi, sub_ne_zero.mpr (hz i hi)]
      <;> ring

noncomputable def paramsNum (q ζ : ℂ) : Fin 6 → ℂ :=
  ![ζ, q / ζ, ζ ^ 2, q / ζ ^ 2, q, q]

noncomputable def paramsA (q ζ : ℂ) : Fin 6 → ℂ :=
  ![q / ζ ^ 2, ζ ^ 2, q / ζ, ζ, q, q]

noncomputable def paramsB (q ζ : ℂ) : Fin 6 → ℂ :=
  ![ζ, q / ζ, ζ ^ 2, q / ζ ^ 2, q, q]

noncomputable def paramsC (q ζ : ℂ) : Fin 6 → ℂ :=
  ![ζ, q / ζ, ζ, q / ζ, q, q]

def offsetsA (m : ℤ) : Fin 6 → ℤ :=
  ![-m - 1, m + 1, -m - 1, m + 1, -m - 1, m]

def offsetsB (m : ℤ) : Fin 6 → ℤ :=
  ![-m, m, -m, m, -m - 1, m]

def offsetsC (m : ℤ) : Fin 6 → ℤ :=
  ![-m, m, m + 1, -m - 1, -m - 1, m]

noncomputable def finiteSix (q : ℂ) (a : Fin 6 → ℂ) (N : ℕ) : ℂ :=
  ∏ i : Fin 6, finiteQPoch (a i) q N

noncomputable def infiniteSix (q : ℂ) (a : Fin 6 → ℂ) : ℂ :=
  ∏ i : Fin 6, qPochhammerInfinity (a i) q

/-- Product-of-inverses presentation is convenient for uniform bounds.
    It is algebraically the quotient by the six-factor denominator. -/
noncomputable def correction
    (q : ℂ) (b a : Fin 6 → ℂ) (d : Fin 6 → ℤ) (N : ℕ) : ℂ :=
  finiteSix q b N *
    ∏ i : Fin 6,
      (finiteQPoch (a i) q ((N : ℤ) + d i).toNat)⁻¹

noncomputable def correctionLimit
    (q : ℂ) (b a : Fin 6 → ℂ) : ℂ :=
  infiniteSix q b *
    ∏ i : Fin 6, (qPochhammerInfinity (a i) q)⁻¹

noncomputable def rhoA (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  correction q (paramsNum q ζ) (paramsA q ζ) (offsetsA m) N

noncomputable def rhoB (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  correction q (paramsNum q ζ) (paramsB q ζ) (offsetsB m) N

noncomputable def rhoC (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  correction q (paramsNum q ζ) (paramsC q ζ) (offsetsC m) N

noncomputable def ratioInfinity (q ζ : ℂ) : ℂ :=
  (qPochhammerInfinity (ζ ^ 2) q *
    qPochhammerInfinity (q / ζ ^ 2) q) /
  (qPochhammerInfinity ζ q * qPochhammerInfinity (q / ζ) q)

/-- We keep the weights in the exact Sigma parameterization. -/
noncomputable def coeffA (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  rhoA q ζ N m * ζ ^ 3 *
    ((-1 : ℂ) ^ m * (ζ ^ (3 : ℕ)) ^ m *
      q ^ (3 * m * (m + 1) / 2))

noncomputable def coeffB (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  rhoB q ζ N m *
    ((-1 : ℂ) ^ m * (ζ ^ (-3 : ℤ)) ^ m *
      q ^ (3 * m * (m + 1) / 2))

noncomputable def coeffC (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  rhoC q ζ N m * (-ζ) *
    ((-1 : ℂ) ^ m * q ^ (3 * m * (m + 1) / 2))

noncomputable def termA (q ζ z : ℂ) (m : ℤ) : ℂ :=
  ζ ^ 3 * SigmaTerm (z * ζ) (ζ ^ 3) q m

noncomputable def termB (q ζ z : ℂ) (m : ℤ) : ℂ :=
  SigmaTerm (z / ζ) (ζ ^ (-3 : ℤ)) q m

noncomputable def termC (q ζ z : ℂ) (m : ℤ) : ℂ :=
  -ζ * SigmaTerm z 1 q m

lemma coeffA_div (q ζ z : ℂ) (N : ℕ) (m : ℤ) :
    coeffA q ζ N m / (1 - (z * ζ) * q ^ m) =
      rhoA q ζ N m * termA q ζ z m := by
  simp only [coeffA, termA, SigmaTerm, div_eq_mul_inv]
  ring

lemma coeffB_div (q ζ z : ℂ) (N : ℕ) (m : ℤ) :
    coeffB q ζ N m / (1 - (z / ζ) * q ^ m) =
      rhoB q ζ N m * termB q ζ z m := by
  simp only [coeffB, termB, SigmaTerm, div_eq_mul_inv]
  ring

lemma coeffC_div (q ζ z : ℂ) (N : ℕ) (m : ℤ) :
    coeffC q ζ N m / (1 - z * q ^ m) =
      rhoC q ζ N m * termC q ζ z m := by
  simp only [coeffC, termC, SigmaTerm, one_zpow, mul_one,
    div_eq_mul_inv]
  ring

/-- This is the finite algebra obligation, NOT an available theorem. -/
def FinitePF (q ζ z : ℂ) : Prop :=
  ∀ N : ℕ, 0 < N →
    F_N ζ q z N =
      ((∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
       (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m)) +
       (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m)

/-! ### Missing lemmas for FinitePF (Q8389) -/

/-- Lemma 1: F_N as a rational function P(z)/Q(z).

The numerator is finiteSix(paramsNum, N) and the denominator is
finiteSix(paramsDen, N) where paramsDen = [z/ζ, qζ/z, z, q/z, zζ, q/(zζ)].
-/
noncomputable def paramsDen (q ζ z : ℂ) : Fin 6 → ℂ :=
  ![z / ζ, q * ζ / z, z, q / z, z * ζ, q / (z * ζ)]

lemma F_N_as_rational_function (q ζ z : ℂ) (N : ℕ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0) :
    F_N ζ q z N = finiteSix q (paramsNum q ζ) N / finiteSix q (paramsDen q ζ z) N := by
  dsimp [F_N, paramsNum, paramsDen, finiteSix]
  <;>
  simp [Fin.prod_univ_succ, Fin.prod_univ_zero]
  <;>
  ring_nf

/-! ### Helper lemma for the denominator bridge (Q8444) -/

/-- The centered q-Pochhammer pair identity.

For any x ≠ 0 and q ≠ 0:
x^N * (x;q)_N * (q/x;q)_N = (-1)^N * q^(N(N-1)/2) * ∏_{m∈window N} (x - q^(-m))

This is the key algebraic identity for converting finite q-Pochhammer products
to Lagrange nodal form. The roots are at x = q^(-m) for m ∈ window N.

Numerically verified: q=1/2, x=2/3, N=1 gives LHS = RHS = 1/18.
-/

private lemma window_succ (N : ℕ) :
    window (N + 1) =
      insert (-((N + 1 : ℕ) : ℤ))
        (insert (N : ℤ) (window N)) := by
  ext m
  simp [window]
  omega

private lemma window_prod_succ (q x : ℂ) (N : ℕ) :
    (∏ m ∈ window (N + 1), (x - q ^ (-m))) =
      (x - q ^ (N + 1)) *
        (x - q ^ (-(N : ℤ))) *
          ∏ m ∈ window N, (x - q ^ (-m)) := by
  have hN : (N : ℤ) ∉ window N := by
    simp [window]
  have hneg :
      -((N + 1 : ℕ) : ℤ) ∉
        insert (N : ℤ) (window N) := by
    simp only [Finset.mem_insert, window, Finset.mem_Ico]
    omega
  rw [window_succ N]
  rw [Finset.prod_insert hneg, Finset.prod_insert hN]
  simp only [neg_neg, zpow_natCast]
  ring

private lemma halfprod_succ (N : ℕ) :
    (N + 1) * ((N + 1) - 1) / 2 =
      N * (N - 1) / 2 + N := by
  calc
    (N + 1) * ((N + 1) - 1) / 2
        = Nat.choose (N + 1) 2 :=
      (Nat.choose_two_right (N + 1)).symm
    _ = Nat.choose N 1 + Nat.choose N 2 := by
      simpa [Nat.succ_eq_add_one] using
        Nat.choose_succ_succ N 1
    _ = N + N * (N - 1) / 2 := by
      rw [Nat.choose_one_right, Nat.choose_two_right]
    _ = N * (N - 1) / 2 + N := by
      rw [Nat.add_comm]

private lemma pair_step_factor
    (q x : ℂ) (N : ℕ) (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    x * (1 - x * q ^ N) *
        (1 - (q / x) * q ^ N) =
      (-1 : ℂ) * q ^ N *
        (x - q ^ (N + 1)) *
        (x - q ^ (-(N : ℤ))) := by
  rw [zpow_neg, zpow_natCast]
  field_simp [hx0, pow_ne_zero N hq0]
  rw [pow_succ]
  ring

lemma finiteQPoch_pair_window (q x : ℂ) (N : ℕ) (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    x ^ N * finiteQPoch x q N * finiteQPoch (q / x) q N =
      (-1 : ℂ) ^ N * q ^ (N * (N - 1) / 2) *
        ∏ m ∈ window N, (x - q ^ (-m)) := by
  induction N with
  | zero =>
      simp [window, RNotes.Upstream.finiteQPoch_zero]

  | succ N ih =>
      change
        x ^ (N + 1) *
            finiteQPoch x q (N + 1) *
            finiteQPoch (q / x) q (N + 1) =
          (-1 : ℂ) ^ (N + 1) *
            q ^ ((N + 1) * ((N + 1) - 1) / 2) *
            ∏ m ∈ window (N + 1), (x - q ^ (-m))

      calc
        x ^ (N + 1) *
              finiteQPoch x q (N + 1) *
              finiteQPoch (q / x) q (N + 1)
            =
          (x ^ N *
              finiteQPoch x q N *
              finiteQPoch (q / x) q N) *
            (x * (1 - x * q ^ N) *
              (1 - (q / x) * q ^ N)) := by
                rw [pow_succ,
                  RNotes.Upstream.finiteQPoch_succ x q N,
                  RNotes.Upstream.finiteQPoch_succ (q / x) q N]
                ring

        _ =
          ((-1 : ℂ) ^ N *
              q ^ (N * (N - 1) / 2) *
              ∏ m ∈ window N, (x - q ^ (-m))) *
            ((-1 : ℂ) * q ^ N *
              (x - q ^ (N + 1)) *
              (x - q ^ (-(N : ℤ)))) := by
                rw [ih, pair_step_factor q x N hq0 hx0]

        _ =
          (-1 : ℂ) ^ (N + 1) *
            q ^ ((N + 1) * ((N + 1) - 1) / 2) *
            ∏ m ∈ window (N + 1), (x - q ^ (-m)) := by
                rw [window_prod_succ q x N,
                  halfprod_succ N, pow_succ, pow_add]
                ring

/-! ### Lemma 2: The three pole families from the denominator.

The denominator finiteSix(paramsDen, N) has zeros at:
- z = ζ * q^m for m ∈ window N (from z/ζ and q/(zζ) factors)
- z = q^m / ζ for m ∈ window N (from qζ/z and zζ factors)
- z = q^m for m ∈ window N (from z and q/z factors)
-/
noncomputable def poleFamilyA (q ζ : ℂ) (N : ℕ) : Finset ℂ :=
  Finset.image (fun m : ℤ => ζ * q ^ m) (window N)

noncomputable def poleFamilyB (q ζ : ℂ) (N : ℕ) : Finset ℂ :=
  Finset.image (fun m : ℤ => q ^ m / ζ) (window N)

noncomputable def poleFamilyC (q : ℂ) (N : ℕ) : Finset ℂ :=
  Finset.image (fun m : ℤ => q ^ m) (window N)

/-! ### Corrected pole infrastructure for Lagrange partial fractions -/

set_option backward.isDefEq.respectTransparency false in
/-- The type of Watson pole families: A (poles q^(-m)/ζ), B (poles ζ*q^(-m)), C (poles q^(-m)).

These are coefficient-indexed: for coefficient index m ∈ window N, the actual pole
is q^(-m)/ζ for A, ζ*q^(-m) for B, and q^(-m) for C.

This matches the denominators in termA/B/C:
- termA: 1 - (z*ζ)*q^m = 1 - z/(q^(-m)/ζ)
- termB: 1 - (z/ζ)*q^m = 1 - z/(ζ*q^(-m))
- termC: 1 - z*q^m = 1 - z/q^(-m)
-/
inductive WatsonPoleKind
  | A
  | B
  | C
  deriving DecidableEq, Fintype

/-- The combined Watson pole set: (WatsonPoleKind × window N).

Total cardinality is 6N for N > 0.
-/
noncomputable def watsonPoleSet (N : ℕ) : Finset (WatsonPoleKind × ℤ) :=
  Finset.univ.product (window N)

/-- The node map for Watson poles.

For coefficient index m ∈ window N:
- A: pole at q^(-m)/ζ
- B: pole at ζ*q^(-m)
- C: pole at q^(-m)
-/
noncomputable def watsonPoleNode (q ζ : ℂ) : WatsonPoleKind × ℤ → ℂ
  | (.A, m) => q ^ (-m) / ζ
  | (.B, m) => ζ * q ^ (-m)
  | (.C, m) => q ^ (-m)

/-- The scale factor converting finiteSix(paramsDen, N) to Lagrange.nodal.

The denominator finiteSix(paramsDen, N) is Laurent in z with three inverse-z factors
at each of N levels. Multiplying by z^(3N) clears these to get a polynomial.

The scale factor accounts for:
1. Converting normalized factors (1 - z/r) to monic factors (z - r)
2. The q-power shifts from the finite q-Pochhammer identities

For one pair: x^N * (x;q)_N * (q/x;q)_N = (-1)^N * q^(N(N-1)/2) * ∏_{m=-N}^{N-1} (x - x*q^m)

Three pairs contribute z^(3N) and scale (-1)^(3N) * q^(3*N*(N-1)/2).
-/
noncomputable def watsonScale (q : ℂ) (N : ℕ) : ℂ :=
  (-1 : ℂ) ^ (3 * N) * q ^ (3 * (N * (N - 1) / 2))

/-- The numerator polynomial for the Lagrange partial fraction.

F_N = P(z)/Q(z) where:
- Q(z) = watsonScale * Lagrange.nodal(watsonPoleSet, watsonPoleNode) (after z^(3N) clearing)
- P(z) = (finiteSix(paramsNum, N) / watsonScale) * z^(3N)

The degree is 3N, which is < 6N = card(watsonPoleSet) for N > 0.
-/
noncomputable def watsonNumeratorPoly (q ζ : ℂ) (N : ℕ) : Polynomial ℂ :=
  Polynomial.C (finiteSix q (paramsNum q ζ) N / watsonScale q N) * Polynomial.X ^ (3 * N)

/-! ### Injectivity and nonzero lemmas for watsonPoleNode -/

/-- q-power injectivity for complex numbers with 0 < |q| < 1. -/
lemma zpow_inj_of_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m1 m2 : ℤ)
    (h : q ^ m1 = q ^ m2) : m1 = m2 := by
  have hn : ‖q‖ ^ m1 = ‖q‖ ^ m2 := by rw [← norm_zpow, ← norm_zpow, h]
  exact zpow_right_injective₀ (norm_pos_iff.mpr hq0) (ne_of_lt hq) hn

/-- The watsonPoleNode map is injective on watsonPoleSet N under generic-locus hypotheses.

Within each family (A, B, or C), injectivity follows from 0 < ‖q‖ < 1 and q ≠ 0.
Across families:
- A/C collision: q^(-m)/ζ = q^(-n) implies ζ = q^(n-m), ruled out by hzq
- B/C collision: ζ*q^(-m) = q^(-n) implies ζ = q^(m-n), ruled out by hzq
- A/B collision: q^(-m)/ζ = ζ*q^(-n) implies ζ^2 = q^(n-m), ruled out by hzq2
-/
lemma watsonPoleNode_inj (q ζ : ℂ) (N : ℕ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hzq : ∀ r : ℤ, ζ ≠ q ^ r)
    (hzq2 : ∀ r : ℤ, ζ ^ 2 ≠ q ^ r) :
    Set.InjOn (watsonPoleNode q ζ) (watsonPoleSet N : Set (WatsonPoleKind × ℤ)) := by
  intro ⟨k1, m1⟩ hm1 ⟨k2, m2⟩ hm2 h
  simp only [watsonPoleSet, Finset.mem_product, Finset.mem_univ, true_and] at hm1 hm2
  rcases k1 with (_ | _ | _) <;>
    rcases k2 with (_ | _ | _) <;>
      simp_all [watsonPoleNode]
  · -- A/A: q^m1/ζ = q^m2/ζ implies m1 = m2
    apply_fun (fun x => x * ζ) at h
    field_simp [hzeta0] at h
    exact zpow_inj_of_norm_lt_one q hq hq0 m1 m2 h
  · -- A/B: (q^m1)⁻¹/ζ = ζ*(q^m2)⁻¹ implies ζ^2 = q^(m2-m1), contradiction
    have h2 : (q ^ m1)⁻¹ = ζ * ζ * (q ^ m2)⁻¹ := by
      calc
        (q ^ m1)⁻¹ = ζ * ((q ^ m1)⁻¹ / ζ) := by field_simp [hzeta0]
        _ = ζ * (ζ * (q ^ m2)⁻¹) := by rw [h]
        _ = ζ * ζ * (q ^ m2)⁻¹ := by ring
    have h3 : (q ^ m2) * ((q ^ m1)⁻¹) = ζ * ζ := by
      calc
        (q ^ m2) * ((q ^ m1)⁻¹) = (q ^ m2) * (ζ * ζ * (q ^ m2)⁻¹) := by rw [h2]
        _ = ζ * ζ * ((q ^ m2) * (q ^ m2)⁻¹) := by ring
        _ = ζ * ζ * 1 := by field_simp [hq0]
        _ = ζ * ζ := by ring
    have h1 : ζ * ζ = q ^ (m2 - m1) := by
      calc
        ζ * ζ = (q ^ m2) * ((q ^ m1)⁻¹) := by rw [← h3]
        _ = q ^ m2 * q ^ (-m1) := by simp [zpow_neg]
        _ = q ^ (m2 + -m1) := by rw [zpow_add₀ hq0]
        _ = q ^ (m2 - m1) := by ring
    exact hzq2 (m2 - m1) (by simpa [pow_two] using h1)
  · -- A/C: (q^m1)⁻¹/ζ = (q^m2)⁻¹ implies ζ = q^(m2-m1), contradiction
    have h2 : (q ^ m1)⁻¹ = ζ * (q ^ m2)⁻¹ := by
      calc
        (q ^ m1)⁻¹ = ζ * ((q ^ m1)⁻¹ / ζ) := by field_simp [hzeta0]
        _ = ζ * (q ^ m2)⁻¹ := by rw [h]
    have h3 : (q ^ m2) * ((q ^ m1)⁻¹) = ζ := by
      calc
        (q ^ m2) * ((q ^ m1)⁻¹) = (q ^ m2) * (ζ * (q ^ m2)⁻¹) := by rw [h2]
        _ = ζ * ((q ^ m2) * (q ^ m2)⁻¹) := by ring
        _ = ζ * 1 := by field_simp [hq0]
        _ = ζ := by ring
    have h1 : ζ = q ^ (m2 - m1) := by
      calc
        ζ = (q ^ m2) * ((q ^ m1)⁻¹) := by rw [← h3]
        _ = q ^ m2 * q ^ (-m1) := by simp [zpow_neg]
        _ = q ^ (m2 + -m1) := by rw [zpow_add₀ hq0]
        _ = q ^ (m2 - m1) := by ring
    exact hzq (m2 - m1) h1
  · -- B/A: ζ*(q^m1)⁻¹ = (q^m2)⁻¹/ζ implies ζ^2 = q^(m1-m2), contradiction
    have h2 : ζ * ζ * (q ^ m1)⁻¹ = (q ^ m2)⁻¹ := by
      calc
        ζ * ζ * (q ^ m1)⁻¹ = ζ * (ζ * (q ^ m1)⁻¹) := by ring
        _ = ζ * ((q ^ m2)⁻¹ / ζ) := by rw [h]
        _ = (q ^ m2)⁻¹ := by field_simp [hzeta0]
    have h3 : (q ^ m1) * ((q ^ m2)⁻¹) = ζ * ζ := by
      calc
        (q ^ m1) * ((q ^ m2)⁻¹) = (q ^ m1) * (ζ * ζ * (q ^ m1)⁻¹) := by rw [← h2]
        _ = ζ * ζ * ((q ^ m1) * (q ^ m1)⁻¹) := by ring
        _ = ζ * ζ * 1 := by field_simp [hq0]
        _ = ζ * ζ := by ring
    have h1 : ζ * ζ = q ^ (m1 - m2) := by
      calc
        ζ * ζ = (q ^ m1) * ((q ^ m2)⁻¹) := by rw [← h3]
        _ = q ^ m1 * q ^ (-m2) := by simp [zpow_neg]
        _ = q ^ (m1 + -m2) := by rw [zpow_add₀ hq0]
        _ = q ^ (m1 - m2) := by ring
    exact hzq2 (m1 - m2) (by simpa [pow_two] using h1)
  · -- B/B: ζ*(q^m1)⁻¹ = ζ*(q^m2)⁻¹ implies m1 = m2
    apply_fun (fun x => x / ζ) at h
    field_simp [hzeta0] at h
    exact zpow_inj_of_norm_lt_one q hq hq0 m1 m2 h
  · -- B/C: ζ*(q^m1)⁻¹ = (q^m2)⁻¹ implies ζ = q^(m1-m2), contradiction
    have h3 : (q ^ m1) * ((q ^ m2)⁻¹) = ζ := by
      calc
        (q ^ m1) * ((q ^ m2)⁻¹) = (q ^ m1) * (ζ * (q ^ m1)⁻¹) := by rw [← h]
        _ = ζ * ((q ^ m1) * (q ^ m1)⁻¹) := by ring
        _ = ζ * 1 := by field_simp [hq0]
        _ = ζ := by ring
    have h1 : ζ = q ^ (m1 - m2) := by
      calc
        ζ = (q ^ m1) * ((q ^ m2)⁻¹) := by rw [← h3]
        _ = q ^ m1 * q ^ (-m2) := by simp [zpow_neg]
        _ = q ^ (m1 + -m2) := by rw [zpow_add₀ hq0]
        _ = q ^ (m1 - m2) := by ring
    exact hzq (m1 - m2) h1
  · -- C/A: (q^m1)⁻¹ = (q^m2)⁻¹/ζ implies ζ = q^(m1-m2), contradiction
    have h1 : ζ * (q ^ m1)⁻¹ = (q ^ m2)⁻¹ := by
      calc
        ζ * (q ^ m1)⁻¹ = ζ * ((q ^ m2)⁻¹ / ζ) := by rw [← h]
        _ = (q ^ m2)⁻¹ := by field_simp [hzeta0]
    have h3 : (q ^ m1) * ((q ^ m2)⁻¹) = ζ := by
      calc
        (q ^ m1) * ((q ^ m2)⁻¹) = (q ^ m1) * (ζ * (q ^ m1)⁻¹) := by rw [← h1]
        _ = ζ * ((q ^ m1) * (q ^ m1)⁻¹) := by ring
        _ = ζ * 1 := by field_simp [hq0]
        _ = ζ := by ring
    have h2 : ζ = q ^ (m1 - m2) := by
      calc
        ζ = (q ^ m1) * ((q ^ m2)⁻¹) := by rw [← h3]
        _ = q ^ m1 * q ^ (-m2) := by simp [zpow_neg]
        _ = q ^ (m1 + -m2) := by rw [zpow_add₀ hq0]
        _ = q ^ (m1 - m2) := by ring
    exact hzq (m1 - m2) h2
  · -- C/B: (q^m1)⁻¹ = ζ*(q^m2)⁻¹ implies ζ = q^(m2-m1), contradiction
    have h3 : (q ^ m2) * ((q ^ m1)⁻¹) = ζ := by
      calc
        (q ^ m2) * ((q ^ m1)⁻¹) = (q ^ m2) * (ζ * (q ^ m2)⁻¹) := by rw [← h]
        _ = ζ * ((q ^ m2) * (q ^ m2)⁻¹) := by ring
        _ = ζ * 1 := by field_simp [hq0]
        _ = ζ := by ring
    have h1 : ζ = q ^ (m2 - m1) := by
      calc
        ζ = (q ^ m2) * ((q ^ m1)⁻¹) := by rw [← h3]
        _ = q ^ m2 * q ^ (-m1) := by simp [zpow_neg]
        _ = q ^ (m2 + -m1) := by rw [zpow_add₀ hq0]
        _ = q ^ (m2 - m1) := by ring
    exact hzq (m2 - m1) h1
  · -- C/C: (q^m1)⁻¹ = (q^m2)⁻¹ implies m1 = m2
    apply_fun (fun x => x⁻¹) at h
    simp [zpow_neg] at h
    exact zpow_inj_of_norm_lt_one q hq hq0 m1 m2 h

/-- No watsonPoleNode is zero. -/
lemma watsonPoleNode_ne_zero (q ζ : ℂ) (N : ℕ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    ∀ i ∈ watsonPoleSet N, watsonPoleNode q ζ i ≠ 0 := by
  intro i hi
  simp only [watsonPoleSet, Finset.mem_product, Finset.mem_univ, true_and] at hi
  rcases i with ⟨kind, m⟩
  rcases kind with (_ | _ | _) <;>
    simp_all [watsonPoleNode] <;>
    (try { apply div_ne_zero <;> apply zpow_ne_zero <;> assumption }) <;>
    (try { apply mul_ne_zero <;> assumption }) <;>
    (try { apply zpow_ne_zero <;> assumption })

/-- The cardinality of window N is 2N. -/
lemma window_card (N : ℕ) : (window N).card = 2 * N := by
  simp [window]
  <;>
  (try { rw [Int.card_Ico] })
  <;>
  (try { simp [Int.sub_neg] })
  <;>
  (try { rw [Int.toNat_of_nonneg] })
  <;>
  (try { norm_cast })
  <;>
  (try { ring })
  <;>
  (try { omega })

/-- The cardinality of WatsonPoleKind is 3. -/
lemma watsonPoleKind_card : Fintype.card WatsonPoleKind = 3 := by
  decide

/-- The cardinality of watsonPoleSet N is 6N. -/
lemma watsonPoleSet_card (N : ℕ) : (watsonPoleSet N).card = 6 * N := by
  rw [watsonPoleSet]
  rw [Finset.product_eq_sprod]
  rw [Finset.card_product]
  rw [window_card]
  rw [Finset.card_univ]
  rw [watsonPoleKind_card]
  norm_num
  ring

/-! ### The denominator bridge (Q8444 corrected) -/

/-- Explicit expansion of finiteSix(paramsDen) as a product of six finiteQPoch factors. -/
private lemma finiteSix_paramsDen_explicit
    (q ζ z : ℂ) (N : ℕ) :
    finiteSix q (paramsDen q ζ z) N =
      finiteQPoch (z / ζ) q N *
        finiteQPoch (q * ζ / z) q N *
        finiteQPoch z q N *
        finiteQPoch (q / z) q N *
        finiteQPoch (z * ζ) q N *
        finiteQPoch (q / (z * ζ)) q N := by
  dsimp [finiteSix, paramsDen]
  simp [Fin.prod_univ_succ, Fin.prod_univ_zero]
  ring

/-- The univ finset for WatsonPoleKind is {A, B, C}. -/
private lemma watsonPoleKind_univ :
    (Finset.univ : Finset WatsonPoleKind) =
      {.A, .B, .C} := by
  ext k
  fin_cases k <;> simp

/-- Explicit evaluation of the nodal polynomial at z as a product over the three families. -/
private lemma watson_nodal_eval_explicit
    (q ζ z : ℂ) (N : ℕ) :
    (Lagrange.nodal
        (watsonPoleSet N)
        (watsonPoleNode q ζ)).eval z =
      (∏ m ∈ window N,
          (z - q ^ (-m) / ζ)) *
        (∏ m ∈ window N,
          (z - ζ * q ^ (-m))) *
        (∏ m ∈ window N,
          (z - q ^ (-m))) := by
  rw [Lagrange.eval_nodal]
  rw [watsonPoleSet]
  simp [Finset.prod_product]
  rw [watsonPoleKind_univ]
  simp [watsonPoleNode]
  <;> ring

/-- The product of the three pair-window products equals the nodal polynomial evaluation. -/
private lemma watson_pair_products_eq_nodal
    (q ζ z : ℂ) (N : ℕ)
    (hzeta0 : ζ ≠ 0) :
    (∏ m ∈ window N,
        (z / ζ - q ^ (-m))) *
      (∏ m ∈ window N,
        (z - q ^ (-m))) *
      (∏ m ∈ window N,
        (z * ζ - q ^ (-m))) =
      (Lagrange.nodal
        (watsonPoleSet N)
        (watsonPoleNode q ζ)).eval z := by
  have hcross :
      (∏ m ∈ window N,
          (z / ζ - q ^ (-m))) *
        (∏ m ∈ window N,
          (z * ζ - q ^ (-m))) =
      (∏ m ∈ window N,
          (z - ζ * q ^ (-m))) *
        (∏ m ∈ window N,
          (z - q ^ (-m) / ζ)) := by
    rw [← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m hm
    field_simp [hzeta0]
    <;> ring

  rw [watson_nodal_eval_explicit]
  calc
    (∏ m ∈ window N,
        (z / ζ - q ^ (-m))) *
      (∏ m ∈ window N,
        (z - q ^ (-m))) *
      (∏ m ∈ window N,
        (z * ζ - q ^ (-m))) =
        ((∏ m ∈ window N,
            (z / ζ - q ^ (-m))) *
          (∏ m ∈ window N,
            (z * ζ - q ^ (-m)))) *
        (∏ m ∈ window N,
          (z - q ^ (-m))) := by
            ring
    _ =
        ((∏ m ∈ window N,
            (z - ζ * q ^ (-m))) *
          (∏ m ∈ window N,
            (z - q ^ (-m) / ζ))) *
        (∏ m ∈ window N,
          (z - q ^ (-m))) := by
            rw [hcross]
    _ =
        (∏ m ∈ window N,
            (z - q ^ (-m) / ζ)) *
          (∏ m ∈ window N,
            (z - ζ * q ^ (-m))) *
          (∏ m ∈ window N,
            (z - q ^ (-m))) := by
            ring

/-- The cleared denominator bridge identity.

z^(3N) * finiteSix(paramsDen) = watsonScale * nodal.eval

This is the correct form of the denominator bridge. The factor z^(3N) is needed
because finiteSix(paramsDen) is Laurent in z with three inverse-z factors at
each of N levels.

Numerically verified: q=1/2, ζ=3, z=2, N=1 gives LHS = RHS = 55/24.
-/
lemma finiteSix_paramsDen_eq_nodal_cleared
    (q ζ z : ℂ) (N : ℕ) (hN : 0 < N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0) :
    z ^ (3 * N) * finiteSix q (paramsDen q ζ z) N =
      watsonScale q N *
        (Lagrange.nodal
          (watsonPoleSet N)
          (watsonPoleNode q ζ)).eval z := by
  have hxA : z / ζ ≠ 0 :=
    div_ne_zero hz0 hzeta0
  have hxC : z * ζ ≠ 0 :=
    mul_ne_zero hz0 hzeta0

  have hA :=
    finiteQPoch_pair_window
      q (z / ζ) N hq0 hxA
  have hB :=
    finiteQPoch_pair_window
      q z N hq0 hz0
  have hC :=
    finiteQPoch_pair_window
      q (z * ζ) N hq0 hxC

  have hAparam :
      q / (z / ζ) = q * ζ / z := by
    field_simp [hz0, hzeta0]
    <;> ring
  rw [hAparam] at hA

  have hpowers :
      (z / ζ) ^ N * z ^ N *
          (z * ζ) ^ N =
        z ^ (3 * N) := by
    rw [show 3 * N = N + N + N by ring,
      pow_add, pow_add, div_pow, mul_pow]
    field_simp [pow_ne_zero N hzeta0]
    <;> ring

  have hscale :
      (((-1 : ℂ) ^ N *
          q ^ (N * (N - 1) / 2)) *
        ((-1 : ℂ) ^ N *
          q ^ (N * (N - 1) / 2))) *
        ((-1 : ℂ) ^ N *
          q ^ (N * (N - 1) / 2)) =
      watsonScale q N := by
    unfold watsonScale
    rw [show 3 * N = N + N + N by ring,
      show
        3 * (N * (N - 1) / 2) =
          (N * (N - 1) / 2) +
            (N * (N - 1) / 2) +
            (N * (N - 1) / 2) by ring]
    simp only [pow_add]
    ring

  rw [finiteSix_paramsDen_explicit]
  calc
    z ^ (3 * N) *
        (finiteQPoch (z / ζ) q N *
          finiteQPoch (q * ζ / z) q N *
          finiteQPoch z q N *
          finiteQPoch (q / z) q N *
          finiteQPoch (z * ζ) q N *
          finiteQPoch (q / (z * ζ)) q N)
        =
      ((z / ζ) ^ N *
          finiteQPoch (z / ζ) q N *
          finiteQPoch (q * ζ / z) q N) *
        (z ^ N *
          finiteQPoch z q N *
          finiteQPoch (q / z) q N) *
        ((z * ζ) ^ N *
          finiteQPoch (z * ζ) q N *
          finiteQPoch (q / (z * ζ)) q N) := by
            rw [← hpowers]
            ring
    _ =
      ((-1 : ℂ) ^ N *
          q ^ (N * (N - 1) / 2) *
          ∏ m ∈ window N,
            (z / ζ - q ^ (-m))) *
        ((-1 : ℂ) ^ N *
          q ^ (N * (N - 1) / 2) *
          ∏ m ∈ window N,
            (z - q ^ (-m))) *
        ((-1 : ℂ) ^ N *
          q ^ (N * (N - 1) / 2) *
          ∏ m ∈ window N,
            (z * ζ - q ^ (-m))) := by
            rw [hA, hB, hC]
    _ =
      watsonScale q N *
        ((∏ m ∈ window N,
            (z / ζ - q ^ (-m))) *
          (∏ m ∈ window N,
            (z - q ^ (-m))) *
          (∏ m ∈ window N,
            (z * ζ - q ^ (-m)))) := by
            rw [← hscale]
            ring
    _ =
      watsonScale q N *
        (Lagrange.nodal
          (watsonPoleSet N)
          (watsonPoleNode q ζ)).eval z := by
            rw [watson_pair_products_eq_nodal
              q ζ z N hzeta0]

/-- The quotient form of the denominator bridge (for use in F_N_as_nodal_ratio). -/
lemma finiteSix_paramsDen_eq_nodal
    (q ζ z : ℂ) (N : ℕ) (hN : 0 < N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0) :
    finiteSix q (paramsDen q ζ z) N =
      watsonScale q N *
        (Lagrange.nodal (watsonPoleSet N) (watsonPoleNode q ζ)).eval z /
        z ^ (3 * N) := by
  apply (eq_div_iff (pow_ne_zero _ hz0)).2
  simpa [mul_comm] using
    finiteSix_paramsDen_eq_nodal_cleared q ζ z N hN hq0 hzeta0 hz0

/-- F_N as a ratio of polynomials (Q8444). -/
lemma F_N_as_nodal_ratio
    (q ζ z : ℂ) (N : ℕ) (hN : 0 < N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0) :
    F_N ζ q z N =
      (watsonNumeratorPoly q ζ N).eval z /
        (Lagrange.nodal (watsonPoleSet N) (watsonPoleNode q ζ)).eval z := by
  rw [F_N_as_rational_function q ζ z N hq0 hzeta0 hz0]
  rw [finiteSix_paramsDen_eq_nodal q ζ z N hN hq0 hzeta0 hz0]
  simp only [watsonNumeratorPoly,
    Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-! ### Bridge lemmas for F_N_as_nodal_ratio -/

/-- Lemma 3-5: Residue identification.

The coefficient of 1/(1 - z/(ζ*q^m)) in the partial fraction decomposition
equals rhoA q ζ N m * termA q ζ z m.

This uses q_binomial_shift_int to compute the residue.
-/
lemma rhoA_eq_residueA (q ζ : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hm : m ∈ window N) :
    -- rhoA is the residue coefficient for pole family A (z = ζ*q^m)
    -- The residue computation uses q_binomial_shift_int
    rhoA q ζ N m =
      (finiteQPoch ζ q N * finiteQPoch (q / ζ) q N *
       finiteQPoch (ζ ^ 2) q N * finiteQPoch (q / (ζ ^ 2)) q N *
       finiteQPoch q q N * finiteQPoch q q N) /
      (finiteQPoch (q / (ζ ^ 2)) q ((N : ℤ) + (-m - 1)).toNat *
       finiteQPoch (ζ ^ 2) q ((N : ℤ) + (m + 1)).toNat *
       finiteQPoch (q / ζ) q ((N : ℤ) + (-m - 1)).toNat *
       finiteQPoch ζ q ((N : ℤ) + (m + 1)).toNat *
       finiteQPoch q q ((N : ℤ) + (-m - 1)).toNat *
       finiteQPoch q q ((N : ℤ) + m).toNat) := by
  dsimp [rhoA, correction, paramsNum, paramsA, offsetsA, finiteSix]
  <;>
  simp [Fin.prod_univ_succ, Fin.prod_univ_zero]
  <;>
  ring_nf

lemma rhoB_eq_residueB (q ζ : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hm : m ∈ window N) :
    rhoB q ζ N m =
      (finiteQPoch ζ q N * finiteQPoch (q / ζ) q N *
       finiteQPoch (ζ ^ 2) q N * finiteQPoch (q / (ζ ^ 2)) q N *
       finiteQPoch q q N * finiteQPoch q q N) /
      (finiteQPoch ζ q ((N : ℤ) + (-m)).toNat *
       finiteQPoch (q / ζ) q ((N : ℤ) + m).toNat *
       finiteQPoch (ζ ^ 2) q ((N : ℤ) + (-m)).toNat *
       finiteQPoch (q / (ζ ^ 2)) q ((N : ℤ) + m).toNat *
       finiteQPoch q q ((N : ℤ) + (-m - 1)).toNat *
       finiteQPoch q q ((N : ℤ) + m).toNat) := by
  dsimp [rhoB, correction, paramsNum, paramsB, offsetsB, finiteSix]
  <;>
  simp [Fin.prod_univ_succ, Fin.prod_univ_zero]
  <;>
  ring_nf

lemma rhoC_eq_residueC (q ζ : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hm : m ∈ window N) :
    rhoC q ζ N m =
      (finiteQPoch ζ q N * finiteQPoch (q / ζ) q N *
       finiteQPoch (ζ ^ 2) q N * finiteQPoch (q / (ζ ^ 2)) q N *
       finiteQPoch q q N * finiteQPoch q q N) /
      (finiteQPoch ζ q ((N : ℤ) + (-m)).toNat *
       finiteQPoch (q / ζ) q ((N : ℤ) + m).toNat *
       finiteQPoch ζ q ((N : ℤ) + (m + 1)).toNat *
       finiteQPoch (q / ζ) q ((N : ℤ) + (-m - 1)).toNat *
       finiteQPoch q q ((N : ℤ) + (-m - 1)).toNat *
       finiteQPoch q q ((N : ℤ) + m).toNat) := by
  dsimp [rhoC, correction, paramsNum, paramsC, offsetsC, finiteSix]
  <;>
  simp [Fin.prod_univ_succ, Fin.prod_univ_zero]
  <;>
  ring_nf

/-! ### Q8478: Lagrange coefficient lemmas -/

namespace Q8478

open Filter Topology
open scoped BigOperators

def triNat (N : ℕ) : ℕ := ∑ k ∈ Finset.range N, k

noncomputable def pairScalar (q : ℂ) (N : ℕ) : ℂ :=
  (-1 : ℂ) ^ N * q ^ triNat N

lemma pairScalar_succ (q : ℂ) (N : ℕ) :
    pairScalar q (N + 1) = (-q ^ N) * pairScalar q N := by
  simp only [pairScalar, triNat, Finset.sum_range_succ, pow_add,
    pow_succ]
  ring

lemma pairScalar_cube (q : ℂ) (N : ℕ) :
    pairScalar q N ^ 3 = watsonScale q N := by
  simp [pairScalar, triNat, Finset.sum_range_id, watsonScale,
    mul_pow, ← pow_mul, Nat.mul_comm]

lemma scale_ne_zero (q : ℂ) (N : ℕ) (hq0 : q ≠ 0) :
    watsonScale q N ≠ 0 := by
  unfold watsonScale
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ hq0)

lemma window_succ (N : ℕ) :
    window (N + 1) =
      insert (-(N : ℤ) - 1) (insert (N : ℤ) (window N)) := by
  ext k
  simp only [window, Finset.mem_Ico, Finset.mem_insert,
    Nat.cast_add, Nat.cast_one]
  omega

lemma pair_window (q x : ℂ) (N : ℕ)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    x ^ N * finiteQPoch x q N * finiteQPoch (q / x) q N =
      pairScalar q N * ∏ m ∈ window N, (x - q ^ (-m)) := by
  induction N with
  | zero =>
      simp [pairScalar, triNat, window]
  | succ N ih =>
      have hp : (N : ℤ) ∉ window N := by
        simp [window]
      have hn : -(N : ℤ) - 1 ∉
          insert (N : ℤ) (window N) := by
        simp only [Finset.mem_insert, window, Finset.mem_Ico]
        omega
      have hfactor :
          x * (1 - x * q ^ N) * (1 - (q / x) * q ^ N) =
            (-q ^ N) * (x - q ^ (-(N : ℤ))) *
              (x - q ^ (N + 1)) := by
        rw [zpow_neg, zpow_natCast, pow_succ]
        field_simp [hx0, pow_ne_zero N hq0]
        <;> ring
      have hnew : q ^ (-(-(N : ℤ) - 1)) = q ^ (N + 1) := by
        rw [show -(-(N : ℤ) - 1) = ((N + 1 : ℕ) : ℤ) by omega,
          zpow_natCast]
      calc
        x ^ (N + 1) * finiteQPoch x q (N + 1) *
            finiteQPoch (q / x) q (N + 1) =
            (x ^ N * finiteQPoch x q N * finiteQPoch (q / x) q N) *
              (x * (1 - x * q ^ N) * (1 - (q / x) * q ^ N)) := by
          rw [pow_succ, finiteQPoch_succ, finiteQPoch_succ]
          ring
        _ = (pairScalar q N * ∏ m ∈ window N, (x - q ^ (-m))) *
              ((-q ^ N) * (x - q ^ (-(N : ℤ))) *
                (x - q ^ (N + 1))) := by rw [ih, hfactor]
        _ = pairScalar q (N + 1) *
              ∏ m ∈ window (N + 1), (x - q ^ (-m)) := by
          rw [pairScalar_succ, window_succ,
            Finset.prod_insert hn, Finset.prod_insert hp, hnew]
          ring

noncomputable def pair (q x : ℂ) (N : ℕ) : ℂ :=
  finiteQPoch x q N * finiteQPoch (q / x) q N

lemma den_pairs (q ζ z : ℂ) (N : ℕ)
    (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0) :
    finiteSix q (paramsDen q ζ z) N =
      pair q (z / ζ) N * pair q z N * pair q (z * ζ) N := by
  have hd : q / (z / ζ) = q * ζ / z := by
    field_simp [hzeta0, hz0]
    <;> ring
  simp [finiteSix, paramsDen, pair, Fin.prod_univ_succ, hd]
  <;> ring

lemma prod_kind (f : WatsonPoleKind → ℂ) :
    (∏ k : WatsonPoleKind, f k) = f .A * f .B * f .C := by
  have hu : (Finset.univ : Finset WatsonPoleKind) =
      {WatsonPoleKind.A, WatsonPoleKind.B, WatsonPoleKind.C} := by
    decide
  rw [hu]
  simp [mul_assoc]

lemma eval_nodal_three (q ζ z : ℂ) (N : ℕ) :
    (Lagrange.nodal (watsonPoleSet N) (watsonPoleNode q ζ)).eval z =
      (∏ m ∈ window N, (z - q ^ (-m) / ζ)) *
      (∏ m ∈ window N, (z - ζ * q ^ (-m))) *
      (∏ m ∈ window N, (z - q ^ (-m))) := by
  rw [Lagrange.eval_nodal, watsonPoleSet]
  simp [Finset.prod_product]
  rw [prod_kind]
  simp [watsonPoleNode]
  <;> ring

lemma cleared_bridge (q ζ z : ℂ) (N : ℕ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0) :
    z ^ (3 * N) * finiteSix q (paramsDen q ζ z) N =
      watsonScale q N *
        (Lagrange.nodal (watsonPoleSet N) (watsonPoleNode q ζ)).eval z := by
  have hB := pair_window q (z / ζ) N hq0 (div_ne_zero hz0 hzeta0)
  have hC := pair_window q z N hq0 hz0
  have hA := pair_window q (z * ζ) N hq0 (mul_ne_zero hz0 hzeta0)
  have hpow : (z / ζ) ^ N * z ^ N * (z * ζ) ^ N = z ^ (3 * N) := by
    rw [div_pow, mul_pow, show 3 * N = N * 3 by omega, pow_mul]
    field_simp [pow_ne_zero N hzeta0]
    <;> ring
  have hprod :
      (∏ m ∈ window N, (z / ζ - q ^ (-m))) *
      (∏ m ∈ window N, (z - q ^ (-m))) *
      (∏ m ∈ window N, (z * ζ - q ^ (-m))) =
        (Lagrange.nodal (watsonPoleSet N) (watsonPoleNode q ζ)).eval z := by
    rw [eval_nodal_three]
    simp only [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m hm
    field_simp [hzeta0]
    <;> ring
  calc
    z ^ (3 * N) * finiteSix q (paramsDen q ζ z) N =
        ((z / ζ) ^ N * finiteQPoch (z / ζ) q N *
          finiteQPoch (q / (z / ζ)) q N) *
        (z ^ N * finiteQPoch z q N * finiteQPoch (q / z) q N) *
        ((z * ζ) ^ N * finiteQPoch (z * ζ) q N *
          finiteQPoch (q / (z * ζ)) q N) := by
      rw [den_pairs q ζ z N hzeta0 hz0, ← hpow]
      unfold pair
      ring
    _ = (pairScalar q N * ∏ m ∈ window N, (z / ζ - q ^ (-m))) *
        (pairScalar q N * ∏ m ∈ window N, (z - q ^ (-m))) *
        (pairScalar q N * ∏ m ∈ window N, (z * ζ - q ^ (-m))) := by
      rw [hB, hC, hA]
    _ = pairScalar q N ^ 3 *
        ((∏ m ∈ window N, (z / ζ - q ^ (-m))) *
         (∏ m ∈ window N, (z - q ^ (-m))) *
         (∏ m ∈ window N, (z * ζ - q ^ (-m)))) := by ring
    _ = _ := by rw [pairScalar_cube, hprod]

lemma cancel_at_one {f g : ℂ → ℂ}
    (hf : ContinuousAt f 1) (hg : ContinuousAt g 1)
    (h : ∀ t : ℂ, t ≠ 0 → (1 - t) * f t = (1 - t) * g t) :
    f 1 = g 1 := by
  have hzero : ∀ᶠ t : ℂ in 𝓝[≠] (1 : ℂ), t ≠ 0 :=
    (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)).filter_mono
      nhdsWithin_le_nhds
  have hone : ∀ᶠ t : ℂ in 𝓝[≠] (1 : ℂ), t ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have he : f =ᶠ[𝓝[≠] (1 : ℂ)] g := by
    filter_upwards [hzero, hone] with t ht0 ht1
    exact mul_left_cancel₀ (sub_ne_zero.mpr ht1.symm) (h t ht0)
  exact tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

lemma scalar_residue (u c r e g : ℂ) (d : ℕ)
    (hc : c ≠ 0) (hr : r ≠ 0)
    (h : r ^ d * g = -(c * r) * e) :
    -((u / c) * r ^ d) * e⁻¹ / r = u / g := by
  have he : e = -(r ^ d * g) / (c * r) := by
    apply (eq_div_iff (mul_ne_zero hc hr)).2
    linear_combination h
  rw [he]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg, inv_inv]
  calc
    _ = u * (c * c⁻¹) * (r ^ d * (r ^ d)⁻¹) * (r * r⁻¹) * g⁻¹ := by
      ring
    _ = u * g⁻¹ := by
      rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ (pow_ne_zero d hr),
        mul_inv_cancel₀ hr]
      ring

lemma coeff_from_regularizer
    (q ζ : ℂ) (N : ℕ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (i : WatsonPoleKind × ℤ) (hi : i ∈ watsonPoleSet N)
    (g : ℂ → ℂ) (hg : ContinuousAt g 1)
    (hden : ∀ t : ℂ, t ≠ 0 →
      finiteSix q (paramsDen q ζ (watsonPoleNode q ζ i * t)) N =
        (1 - t) * g t) :
    -(watsonNumeratorPoly q ζ N).eval (watsonPoleNode q ζ i) *
        Lagrange.nodalWeight (watsonPoleSet N) (watsonPoleNode q ζ) i /
        watsonPoleNode q ζ i = finiteSix q (paramsNum q ζ) N / g 1 := by
  let r : ℂ := watsonPoleNode q ζ i
  let e : Polynomial ℂ :=
    Lagrange.nodal ((watsonPoleSet N).erase i) (watsonPoleNode q ζ)
  have hr0 : r ≠ 0 := watsonPoleNode_ne_zero q ζ N hq0 hzeta0 i hi
  have hp (t : ℂ) :
      (Lagrange.nodal (watsonPoleSet N) (watsonPoleNode q ζ)).eval (r * t) =
        (r * t - r) * e.eval (r * t) := by
    rw [Lagrange.nodal_eq_mul_nodal_erase hi]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, r]
    <;> ring
  have hf : ContinuousAt (fun t : ℂ => (r * t) ^ (3 * N) * g t) 1 :=
    ((continuousAt_const.mul continuousAt_id).pow (3 * N)).mul hg
  have hh : ContinuousAt
      (fun t : ℂ => -(watsonScale q N * r) * e.eval (r * t)) 1 :=
    continuousAt_const.mul
      (e.continuousAt.comp (continuousAt_const.mul continuousAt_id))
  have hrel : r ^ (3 * N) * g 1 =
      -(watsonScale q N * r) * e.eval r := by
    have h := cancel_at_one hf hh (by
      intro t ht
      have hb := cleared_bridge q ζ (r * t) N hq0 hzeta0
        (mul_ne_zero hr0 ht)
      rw [hden t ht, hp t] at hb
      have ht1 : r * t - r = -r * (1 - t) := by ring
      rw [ht1] at hb
      ring_nf at hb ⊢
      rw [← hb]
      <;> ring)
    simpa only [mul_one] using h
  simp only [watsonNumeratorPoly, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
  exact scalar_residue (finiteSix q (paramsNum q ζ) N)
    (watsonScale q N) r (e.eval r) (g 1) (3 * N)
    (scale_ne_zero q N hq0) hr0 hrel

end Q8478

/-! ### Q8530: Lagrange coefficient regularizers -/

private lemma q8530_finiteQPoch_continuous_param (q : ℂ) :
    ∀ N : ℕ, Continuous (fun x : ℂ => finiteQPoch x q N)
  | 0 => by
      simpa only [finiteQPoch_zero] using
        (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | N + 1 => by
      have ih := q8530_finiteQPoch_continuous_param q N
      first | exact ih.mul (continuous_const.sub (continuous_id.mul continuous_const))
            | (have hsimpa_aux := ih.mul (continuous_const.sub (continuous_id.mul continuous_const)); simp only [finiteQPoch_succ, Continuous] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := ih.mul (continuous_const.sub (continuous_id.mul continuous_const)); simp only [finiteQPoch_succ, Continuous] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta finiteQPoch_succ; simpa only [finiteQPoch_succ, Continuous] using ih.mul (continuous_const.sub (continuous_id.mul continuous_const)))
            | (delta Continuous; simpa only [finiteQPoch_succ, Continuous] using ih.mul (continuous_const.sub (continuous_id.mul continuous_const)))
            | simpa only [finiteQPoch_succ, Continuous] using ih.mul (continuous_const.sub (continuous_id.mul continuous_const))

private lemma q8530_shiftedPair_continuousAt_arg
    (q : ℂ) (N : ℕ) (m : ℤ) {x : ℂ} (hx : x ≠ 0) :
    ContinuousAt (fun t : ℂ => shiftedPair q t N m) x := by
  unfold shiftedPair
  exact
    ((q8530_finiteQPoch_continuous_param q N).continuousAt.comp
      (continuousAt_id.mul continuousAt_const)).mul
    ((q8530_finiteQPoch_continuous_param q N).continuousAt.comp
      (continuousAt_const.div continuousAt_id hx))

private lemma q8530_shiftPhase_continuousAt_arg
    (q : ℂ) (m : ℤ) {x : ℂ} (hx : x ≠ 0) :
    ContinuousAt (fun t : ℂ => shiftPhase q t m) x := by
  unfold shiftPhase
  exact
    (continuousAt_const.mul continuousAt_const).mul
      (continuousAt_id.zpow₀ m (Or.inl hx))

private noncomputable def q8530_singularReg
    (q : ℂ) (N : ℕ) (m : ℤ) (t : ℂ) : ℂ :=
  shiftPhase q t m *
    finiteQPoch (q / t) q ((N : ℤ) + m).toNat *
    finiteQPoch (t * q) q ((N : ℤ) - m - 1).toNat

private lemma q8530_singularReg_continuousAt_arg
    (q : ℂ) (N : ℕ) (m : ℤ) {x : ℂ} (hx : x ≠ 0) :
    ContinuousAt (fun t : ℂ => q8530_singularReg q N m t) x := by
  unfold q8530_singularReg
  exact
    ((q8530_shiftPhase_continuousAt_arg q m hx).mul
      ((q8530_finiteQPoch_continuous_param q ((N : ℤ) + m).toNat).continuousAt.comp
        (continuousAt_const.div continuousAt_id hx))).mul
      ((q8530_finiteQPoch_continuous_param q
          ((N : ℤ) - m - 1).toNat).continuousAt.comp
        (continuousAt_id.mul continuousAt_const))

private lemma q8530_shiftedPair_regularized
    (q : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (t : ℂ) (ht : t ≠ 0) :
    shiftedPair q t N m = (1 - t) * q8530_singularReg q N m t := by
  have hm' : -(N : ℤ) ≤ m ∧ m < (N : ℤ) := by
    simpa only [window, Finset.mem_Ico] using hm
  have hlen :
      ((N : ℤ) - m).toNat =
        ((N : ℤ) - m - 1).toNat + 1 := by
    omega
  rw [shiftedPair_eq q t hq0 ht N m hm, hlen,
    RNotes.finiteQPoch_succ_head]
  unfold q8530_singularReg
  ring

private noncomputable def q8530_reflectedSingularReg
    (q : ℂ) (N : ℕ) (m : ℤ) (t : ℂ) : ℂ :=
  -q8530_singularReg q N (-m - 1) (1 / t) / t

private lemma q8530_reflectedPair_regularized
    (q : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (t : ℂ) (ht : t ≠ 0) :
    shiftedPair q (1 / t) N (-m - 1) =
      (1 - t) * q8530_reflectedSingularReg q N m t := by
  have hj : -m - 1 ∈ window N :=
    mirror_mem_window hm
  have ht' : (1 / t : ℂ) ≠ 0 :=
    div_ne_zero one_ne_zero ht
  have h :=
    q8530_shiftedPair_regularized
      q N (-m - 1) hj hq0 (1 / t) ht'
  rw [h]
  unfold q8530_reflectedSingularReg
  field_simp [ht]
  <;> ring

private lemma q8530_reflectedSingularReg_continuousAt_one
    (q : ℂ) (N : ℕ) (m : ℤ) :
    ContinuousAt (fun t : ℂ => q8530_reflectedSingularReg q N m t) 1 := by
  have hinv : ContinuousAt (fun t : ℂ => 1 / t) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hs : ContinuousAt (fun y : ℂ => q8530_singularReg q N (-m - 1) y)
      ((fun t : ℂ => 1 / t) 1) :=
    q8530_singularReg_continuousAt_arg q N (-m - 1) (by norm_num)
  unfold q8530_reflectedSingularReg
  exact ((hs.comp hinv).neg).div continuousAt_id one_ne_zero
private lemma q8530_pair_eq_shiftedPair
    (q x : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    Q8478.pair q (x * q ^ (-m)) N =
      shiftedPair q x N m := by
  unfold Q8478.pair shiftedPair
  have hpow : q ^ (1 + m) = q * q ^ m := by
    rw [zpow_add₀ hq0, zpow_one]
  have h :
      q / (x * q ^ (-m)) = q ^ (1 + m) / x := by
    rw [zpow_neg, hpow]
    field_simp [hq0, hx0]
    <;> ring
  rw [h]

private lemma q8530_pair_eq_reflectedPair
    (q x : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    Q8478.pair q (q ^ (-m) / x) N =
      shiftedPair q x N (-m - 1) := by
  unfold Q8478.pair
  have hpow : q ^ (1 + m) = q * q ^ m := by
    rw [zpow_add₀ hq0, zpow_one]
  have h :
      q / (q ^ (-m) / x) = q ^ (1 + m) * x := by
    rw [zpow_neg, hpow]
    field_simp [hq0, hx0]
    <;> ring
  rw [h]
  exact reflected_pair q x N m

/-! ### Lagrange coefficient lemmas using Q8530 helpers -/

/-! Corrected regularizers: replace singular shiftedPair with its regularized form.

The original q8530_gA/B/C contained the singular shiftedPair itself, which already
contributes a factor (1-t). The corrected versions use q8530_reflectedSingularReg
and q8530_singularReg instead.
-/

private noncomputable def q8530_regA
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (t : ℂ) : ℂ :=
  shiftedPair q (ζ ^ 2 / t) N (-m - 1) *
    shiftedPair q (ζ / t) N (-m - 1) *
    q8530_reflectedSingularReg q N m t

private noncomputable def q8530_regB
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (t : ℂ) : ℂ :=
  q8530_singularReg q N m t *
    shiftedPair q (ζ * t) N m *
    shiftedPair q (ζ ^ 2 * t) N m

private noncomputable def q8530_regC
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (t : ℂ) : ℂ :=
  shiftedPair q (ζ / t) N (-m - 1) *
    q8530_singularReg q N m t *
    shiftedPair q (ζ * t) N m

/-! Helper lemmas for the regularizers -/

private lemma q8530_regA_continuousAt_one
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hzeta0 : ζ ≠ 0) :
    ContinuousAt (fun t : ℂ => q8530_regA q ζ N m t) 1 := by
  have h1 : ContinuousAt (fun t : ℂ => ζ ^ 2 / t) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have h2 : ContinuousAt (fun t : ℂ => ζ / t) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have s1 : ContinuousAt (fun y : ℂ => shiftedPair q y N (-m - 1))
      ((fun t : ℂ => ζ ^ 2 / t) 1) :=
    q8530_shiftedPair_continuousAt_arg q N (-m - 1) (by simp [hzeta0])
  have s2 : ContinuousAt (fun y : ℂ => shiftedPair q y N (-m - 1))
      ((fun t : ℂ => ζ / t) 1) :=
    q8530_shiftedPair_continuousAt_arg q N (-m - 1) (by simp [hzeta0])
  unfold q8530_regA
  exact ((s1.comp h1).mul (s2.comp h2)).mul
    (q8530_reflectedSingularReg_continuousAt_one q N m)
private lemma q8530_regB_continuousAt_one
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hzeta0 : ζ ≠ 0) :
    ContinuousAt (fun t : ℂ => q8530_regB q ζ N m t) 1 := by
  have h1 : ContinuousAt (fun t : ℂ => ζ * t) 1 :=
    continuousAt_const.mul continuousAt_id
  have h2 : ContinuousAt (fun t : ℂ => ζ ^ 2 * t) 1 :=
    continuousAt_const.mul continuousAt_id
  have s1 : ContinuousAt (fun y : ℂ => shiftedPair q y N m)
      ((fun t : ℂ => ζ * t) 1) :=
    q8530_shiftedPair_continuousAt_arg q N m (by simp [hzeta0])
  have s2 : ContinuousAt (fun y : ℂ => shiftedPair q y N m)
      ((fun t : ℂ => ζ ^ 2 * t) 1) :=
    q8530_shiftedPair_continuousAt_arg q N m (by simp [hzeta0])
  unfold q8530_regB
  exact ((q8530_singularReg_continuousAt_arg q N m one_ne_zero).mul
    (s1.comp h1)).mul (s2.comp h2)
private lemma q8530_regC_continuousAt_one
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hzeta0 : ζ ≠ 0) :
    ContinuousAt (fun t : ℂ => q8530_regC q ζ N m t) 1 := by
  have h1 : ContinuousAt (fun t : ℂ => ζ / t) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have h2 : ContinuousAt (fun t : ℂ => ζ * t) 1 :=
    continuousAt_const.mul continuousAt_id
  have s1 : ContinuousAt (fun y : ℂ => shiftedPair q y N (-m - 1))
      ((fun t : ℂ => ζ / t) 1) :=
    q8530_shiftedPair_continuousAt_arg q N (-m - 1) (by simp [hzeta0])
  have s2 : ContinuousAt (fun y : ℂ => shiftedPair q y N m)
      ((fun t : ℂ => ζ * t) 1) :=
    q8530_shiftedPair_continuousAt_arg q N m (by simp [hzeta0])
  unfold q8530_regC
  exact ((s1.comp h1).mul
    (q8530_singularReg_continuousAt_arg q N m one_ne_zero)).mul (s2.comp h2)
private lemma q8530_regA_den
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (t : ℂ) (ht : t ≠ 0) :
    finiteSix q
        (paramsDen q ζ
          (watsonPoleNode q ζ (WatsonPoleKind.A, m) * t)) N =
      (1 - t) * q8530_regA q ζ N m t := by
  have hu : q ^ m ≠ 0 := zpow_ne_zero _ hq0
  have hneg : q ^ (-m) = (q ^ m)⁻¹ := zpow_neg q m
  have p1 : q ^ (-(-m - 1)) = q ^ m * q := by
    rw [show -(-m - 1) = m + 1 by ring, zpow_add₀ hq0, zpow_one]
  have p2 : q ^ (1 + (-m - 1)) = (q ^ m)⁻¹ := by
    rw [show (1 : ℤ) + (-m - 1) = -m by ring, zpow_neg]
  have p3 : q ^ (1 + m) = q ^ m * q := by rw [add_comm, zpow_add₀ hq0, zpow_one]
  rw [finiteSix_paramsDen_explicit]
  simp only [watsonPoleNode]
  rw [show (1 - t) * q8530_regA q ζ N m t =
      shiftedPair q (ζ ^ 2 / t) N (-m - 1) * shiftedPair q (ζ / t) N (-m - 1) *
        ((1 - t) * q8530_reflectedSingularReg q N m t) by
      unfold q8530_regA; ring,
    ← q8530_reflectedPair_regularized q N m hm hq0 t ht]
  unfold shiftedPair
  simp only [p1, p2, hneg]
  have e1 : (q ^ m)⁻¹ / ζ * t / ζ = (q ^ m)⁻¹ / (ζ ^ 2 / t) := by field_simp
  have e2 : q * ζ / ((q ^ m)⁻¹ / ζ * t) = ζ ^ 2 / t * (q ^ m * q) := by field_simp
  have e3 : (q ^ m)⁻¹ / ζ * t = (q ^ m)⁻¹ / (ζ / t) := by field_simp
  have e4 : q / ((q ^ m)⁻¹ / ζ * t) = ζ / t * (q ^ m * q) := by field_simp
  have e5 : (q ^ m)⁻¹ / ζ * t * ζ = (q ^ m)⁻¹ / (1 / t) := by field_simp
  have e6 : q / ((q ^ m)⁻¹ / ζ * t * ζ) = 1 / t * (q ^ m * q) := by field_simp
  rw [e1, e2, e4, e6, e5, e3]
  ring
private lemma q8530_regB_den
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (t : ℂ) (ht : t ≠ 0) :
    finiteSix q
        (paramsDen q ζ
          (watsonPoleNode q ζ (WatsonPoleKind.B, m) * t)) N =
      (1 - t) * q8530_regB q ζ N m t := by
  have hqm : q ^ (-m) ≠ 0 := zpow_ne_zero _ hq0
  have hqm1 : q ^ (1 + m) = q * q ^ m := by rw [zpow_add₀ hq0, zpow_one]
  have hneg : q ^ (-m) = (q ^ m)⁻¹ := zpow_neg q m
  have hqm' : q ^ m ≠ 0 := zpow_ne_zero _ hq0
  rw [finiteSix_paramsDen_explicit]
  simp only [watsonPoleNode]
  rw [show (1 - t) * q8530_regB q ζ N m t =
      ((1 - t) * q8530_singularReg q N m t) *
        shiftedPair q (ζ * t) N m * shiftedPair q (ζ ^ 2 * t) N m by
      unfold q8530_regB; ring,
    ← q8530_shiftedPair_regularized q N m hm hq0 t ht]
  unfold shiftedPair
  have e1 : ζ * q ^ (-m) * t / ζ = t * q ^ (-m) := by field_simp
  have e2 : q * ζ / (ζ * q ^ (-m) * t) = q ^ (1 + m) / t := by
    rw [hqm1, hneg]; field_simp
  have e3 : ζ * q ^ (-m) * t = ζ * t * q ^ (-m) := by ring
  have e4 : q / (ζ * q ^ (-m) * t) = q ^ (1 + m) / (ζ * t) := by
    rw [hqm1, hneg]; field_simp
  have e5 : ζ * q ^ (-m) * t * ζ = ζ ^ 2 * t * q ^ (-m) := by ring
  have e6 : q / (ζ * q ^ (-m) * t * ζ) = q ^ (1 + m) / (ζ ^ 2 * t) := by
    rw [hqm1, hneg]; field_simp
  rw [e1, e2, e4, e6, e5, e3]
  ring
private lemma q8530_regC_den
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (t : ℂ) (ht : t ≠ 0) :
    finiteSix q
        (paramsDen q ζ
          (watsonPoleNode q ζ (WatsonPoleKind.C, m) * t)) N =
      (1 - t) * q8530_regC q ζ N m t := by
  have hu : q ^ m ≠ 0 := zpow_ne_zero _ hq0
  have hneg : q ^ (-m) = (q ^ m)⁻¹ := zpow_neg q m
  have p1 : q ^ (-(-m - 1)) = q ^ m * q := by
    rw [show -(-m - 1) = m + 1 by ring, zpow_add₀ hq0, zpow_one]
  have p2 : q ^ (1 + (-m - 1)) = (q ^ m)⁻¹ := by
    rw [show (1 : ℤ) + (-m - 1) = -m by ring, zpow_neg]
  have p3 : q ^ (1 + m) = q ^ m * q := by rw [add_comm, zpow_add₀ hq0, zpow_one]
  rw [finiteSix_paramsDen_explicit]
  simp only [watsonPoleNode]
  rw [show (1 - t) * q8530_regC q ζ N m t =
      shiftedPair q (ζ / t) N (-m - 1) * ((1 - t) * q8530_singularReg q N m t) *
        shiftedPair q (ζ * t) N m by
      unfold q8530_regC; ring,
    ← q8530_shiftedPair_regularized q N m hm hq0 t ht]
  unfold shiftedPair
  simp only [p1, p2, p3, hneg]
  have e1 : (q ^ m)⁻¹ * t / ζ = (q ^ m)⁻¹ / (ζ / t) := by field_simp
  have e2 : q * ζ / ((q ^ m)⁻¹ * t) = ζ / t * (q ^ m * q) := by field_simp
  have e3 : q / ((q ^ m)⁻¹ * t) = q ^ m * q / t := by field_simp
  have e4 : (q ^ m)⁻¹ * t * ζ = ζ * t * (q ^ m)⁻¹ := by ring
  have e5 : q / ((q ^ m)⁻¹ * t * ζ) = q ^ m * q / (ζ * t) := by field_simp
  have e6 : (q ^ m)⁻¹ * t = t * (q ^ m)⁻¹ := by ring
  rw [e1, e2, e3, e5, e4, e6]
  ring
private lemma q8530_finiteSix_paramsNum_explicit
    (q ζ : ℂ) (N : ℕ) :
    finiteSix q (paramsNum q ζ) N =
      finiteQPoch ζ q N *
      finiteQPoch (q / ζ) q N *
      finiteQPoch (ζ ^ 2) q N *
      finiteQPoch (q / (ζ ^ 2)) q N *
      finiteQPoch q q N *
      finiteQPoch q q N := by
  dsimp [finiteSix, paramsNum]
  simp [Fin.prod_univ_succ, Fin.prod_univ_zero]
  <;> ring

private noncomputable def q8530_residueDenA
    (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  finiteQPoch (q / (ζ ^ 2)) q ((N : ℤ) + (-m - 1)).toNat *
  finiteQPoch (ζ ^ 2) q ((N : ℤ) + (m + 1)).toNat *
  finiteQPoch (q / ζ) q ((N : ℤ) + (-m - 1)).toNat *
  finiteQPoch ζ q ((N : ℤ) + (m + 1)).toNat *
  finiteQPoch q q ((N : ℤ) + (-m - 1)).toNat *
  finiteQPoch q q ((N : ℤ) + m).toNat

private noncomputable def q8530_residueDenB
    (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  finiteQPoch ζ q ((N : ℤ) + (-m)).toNat *
  finiteQPoch (q / ζ) q ((N : ℤ) + m).toNat *
  finiteQPoch (ζ ^ 2) q ((N : ℤ) + (-m)).toNat *
  finiteQPoch (q / (ζ ^ 2)) q ((N : ℤ) + m).toNat *
  finiteQPoch q q ((N : ℤ) + (-m - 1)).toNat *
  finiteQPoch q q ((N : ℤ) + m).toNat

private noncomputable def q8530_residueDenC
    (q ζ : ℂ) (N : ℕ) (m : ℤ) : ℂ :=
  finiteQPoch ζ q ((N : ℤ) + (-m)).toNat *
  finiteQPoch (q / ζ) q ((N : ℤ) + m).toNat *
  finiteQPoch ζ q ((N : ℤ) + (m + 1)).toNat *
  finiteQPoch (q / ζ) q ((N : ℤ) + (-m - 1)).toNat *
  finiteQPoch q q ((N : ℤ) + (-m - 1)).toNat *
  finiteQPoch q q ((N : ℤ) + m).toNat

private lemma q8530_rhoA_eq_num_div_den
    (q ζ : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hm : m ∈ window N) :
    rhoA q ζ N m =
      finiteSix q (paramsNum q ζ) N /
        q8530_residueDenA q ζ N m := by
  simpa only [q8530_residueDenA, q8530_finiteSix_paramsNum_explicit] using
    (rhoA_eq_residueA q ζ N m hq0 hzeta0 hm)

private lemma q8530_rhoB_eq_num_div_den
    (q ζ : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hm : m ∈ window N) :
    rhoB q ζ N m =
      finiteSix q (paramsNum q ζ) N /
        q8530_residueDenB q ζ N m := by
  simpa only [q8530_residueDenB, q8530_finiteSix_paramsNum_explicit] using
    (rhoB_eq_residueB q ζ N m hq0 hzeta0 hm)

private lemma q8530_rhoC_eq_num_div_den
    (q ζ : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hm : m ∈ window N) :
    rhoC q ζ N m =
      finiteSix q (paramsNum q ζ) N /
        q8530_residueDenC q ζ N m := by
  simpa only [q8530_residueDenC, q8530_finiteSix_paramsNum_explicit] using
    (rhoC_eq_residueC q ζ N m hq0 hzeta0 hm)

private lemma q8530_regA_one
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    q8530_regA q ζ N m 1 =
      (shiftPhase q (ζ ^ 2) (-m - 1) *
        shiftPhase q ζ (-m - 1) *
        (-shiftPhase q 1 (-m - 1))) *
      q8530_residueDenA q ζ N m := by
  have hj : -m - 1 ∈ window N :=
    mirror_mem_window hm
  have hz2 : ζ ^ 2 ≠ 0 :=
    pow_ne_zero _ hzeta0
  unfold q8530_regA q8530_reflectedSingularReg q8530_singularReg
  simp only [div_one, one_div, one_mul]
  rw [
    shiftedPair_eq q (ζ ^ 2) hq0 hz2 N (-m - 1) hj,
    shiftedPair_eq q ζ hq0 hzeta0 N (-m - 1) hj
  ]
  rw [show (N : ℤ) - (-m - 1) =
      (N : ℤ) + (m + 1) by ring]
  rw [show (N : ℤ) + (m + 1) - 1 =
      (N : ℤ) + m by ring]
  unfold q8530_residueDenA
  ring

private lemma q8530_regB_one
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    q8530_regB q ζ N m 1 =
      (shiftPhase q 1 m *
        shiftPhase q ζ m *
        shiftPhase q (ζ ^ 2) m) *
      q8530_residueDenB q ζ N m := by
  have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero _ hzeta0
  unfold q8530_regB q8530_singularReg
  simp only [mul_one, div_one, one_mul]
  rw [shiftedPair_eq q ζ hq0 hzeta0 N m hm, shiftedPair_eq q (ζ ^ 2) hq0 hz2 N m hm]
  rw [show (N : ℤ) - m - 1 = (N : ℤ) + (-m - 1) by ring,
    show (N : ℤ) - m = (N : ℤ) + -m by ring]
  unfold q8530_residueDenB
  ring
private lemma q8530_regC_one
    (q ζ : ℂ) (N : ℕ) (m : ℤ) (hm : m ∈ window N)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    q8530_regC q ζ N m 1 =
      (shiftPhase q ζ (-m - 1) *
        shiftPhase q 1 m *
        shiftPhase q ζ m) *
      q8530_residueDenC q ζ N m := by
  have hj : -m - 1 ∈ window N := mirror_mem_window hm
  unfold q8530_regC q8530_singularReg
  simp only [mul_one, div_one, one_mul]
  rw [shiftedPair_eq q ζ hq0 hzeta0 N (-m - 1) hj, shiftedPair_eq q ζ hq0 hzeta0 N m hm]
  rw [show (N : ℤ) - (-m - 1) = (N : ℤ) + (m + 1) by ring,
    show (N : ℤ) - m - 1 = (N : ℤ) + (-m - 1) by ring,
    show (N : ℤ) - m = (N : ℤ) + -m by ring]
  unfold q8530_residueDenC
  ring
private lemma q8530_shiftPhase_inv (q x : ℂ) (m : ℤ) :
    (shiftPhase q x m)⁻¹ =
      (-1 : ℂ) ^ m *
        q ^ (m * (m + 1) / 2) *
        x ^ (-m) := by
  unfold shiftPhase
  simp only [mul_inv_rev]
  have hs :
      (((-1 : ℂ) ^ m)⁻¹) = (-1 : ℂ) ^ m := by
    rw [← inv_zpow]
    norm_num
  have hq :
      (q ^ (-(m * (m + 1) / 2)))⁻¹ =
        q ^ (m * (m + 1) / 2) := by
    rw [zpow_neg, inv_inv]
  have hx :
      (x ^ m)⁻¹ = x ^ (-m) := by
    rw [zpow_neg]
  rw [hs, hq, hx]
  ring

private lemma q8530_negOne_zpow_sq (m : ℤ) :
    ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
  calc
    ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) =
        (-1 : ℂ) ^ (m + m) := by
          rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    _ = (-1 : ℂ) ^ ((2 : ℤ) * m) := by
          congr 1
          ring
    _ = ((-1 : ℂ) ^ (2 : ℤ)) ^ m := by
          rw [zpow_mul]
    _ = 1 := by norm_num

private lemma q8530_negOne_zpow_reflect (m : ℤ) :
    (-1 : ℂ) ^ (-m - 1) = -((-1 : ℂ) ^ m) := by
  have hmul :
      ((-1 : ℂ) ^ (-m - 1)) * ((-1 : ℂ) ^ m) = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [show -m - 1 + m = (-1 : ℤ) by ring]
    norm_num
  have hs2 := q8530_negOne_zpow_sq m
  calc
    (-1 : ℂ) ^ (-m - 1) =
        ((-1 : ℂ) ^ (-m - 1)) *
          (((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m)) := by
            rw [hs2, mul_one]
    _ =
        (((-1 : ℂ) ^ (-m - 1)) * ((-1 : ℂ) ^ m)) *
          ((-1 : ℂ) ^ m) := by ring
    _ = -((-1 : ℂ) ^ m) := by
          rw [hmul]
          ring

private lemma q8530_two_dvd_mul_succ (m : ℤ) :
    (2 : ℤ) ∣ m * (m + 1) := by
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (m + 1), by rw [hk]; ring⟩
  · exact ⟨m * (k + 1), by rw [hk]; ring⟩

private lemma q8530_three_mul_half (m : ℤ) :
    3 * (m * (m + 1) / 2) =
      3 * m * (m + 1) / 2 := by
  rw [show 3 * m * (m + 1) = 3 * (m * (m + 1)) by ring,
    Int.mul_ediv_assoc _ (Int.even_mul_succ_self m).two_dvd]
private lemma q8530_q_tri_cube
    (q : ℂ) (hq0 : q ≠ 0) (m : ℤ) :
    (q ^ (m * (m + 1) / 2) *
        q ^ (m * (m + 1) / 2)) *
      q ^ (m * (m + 1) / 2) =
        q ^ (3 * m * (m + 1) / 2) := by
  calc
    (q ^ (m * (m + 1) / 2) *
        q ^ (m * (m + 1) / 2)) *
      q ^ (m * (m + 1) / 2) =
        q ^ ((m * (m + 1) / 2) +
          (m * (m + 1) / 2) +
          (m * (m + 1) / 2)) := by
            rw [zpow_add₀ hq0, zpow_add₀ hq0]
    _ = q ^ (3 * (m * (m + 1) / 2)) := by
          congr 1
          ring
    _ = q ^ (3 * m * (m + 1) / 2) := by
          rw [q8530_three_mul_half]

private lemma q8530_tri_reflect (m : ℤ) :
    (-m - 1) * ((-m - 1) + 1) / 2 =
      m * (m + 1) / 2 := by
  rw [show
    (-m - 1) * ((-m - 1) + 1) =
      m * (m + 1) by ring]

private lemma q8530_q_phase_reflect (q : ℂ) (m : ℤ) :
    q ^ (3 * (-m - 1) * ((-m - 1) + 1) / 2) =
      q ^ (3 * m * (m + 1) / 2) := by
  congr 1
  rw [show
    3 * (-m - 1) * ((-m - 1) + 1) =
      3 * m * (m + 1) by ring]

private lemma q8530_zeta_phase_B
    (ζ : ℂ) (hzeta0 : ζ ≠ 0) (m : ℤ) :
    ζ ^ (-m) * (ζ ^ (2 : ℕ)) ^ (-m) =
      (ζ ^ (-3 : ℤ)) ^ m := by
  have h2 :
      (ζ ^ (2 : ℕ)) ^ (-m) =
        ζ ^ ((2 : ℤ) * (-m)) := by
    simpa using (zpow_mul ζ (2 : ℤ) (-m)).symm
  have h3 :
      (ζ ^ (-3 : ℤ)) ^ m =
        ζ ^ ((-3 : ℤ) * m) := by
    simpa using (zpow_mul ζ (-3 : ℤ) m).symm
  rw [h2, h3, ← zpow_add₀ hzeta0]
  congr 1
  ring

private lemma q8530_zeta_neg3_reflect
    (ζ : ℂ) (hzeta0 : ζ ≠ 0) (m : ℤ) :
    (ζ ^ (-3 : ℤ)) ^ (-m - 1) =
      ζ ^ (3 : ℕ) * (ζ ^ (3 : ℕ)) ^ m := by
  rw [← zpow_mul, show (-3 : ℤ) * (-m - 1) = 3 + 3 * m by ring,
    zpow_add₀ hzeta0, zpow_mul]
  norm_cast
private lemma q8530_zeta_reflect_product
    (ζ : ℂ) (hzeta0 : ζ ≠ 0) (m : ℤ) :
    ζ ^ (-m) * ζ ^ (-(-m - 1)) = ζ := by
  rw [← zpow_add₀ hzeta0]
  rw [show -m + -(-m - 1) = (1 : ℤ) by ring]
  rw [zpow_one]

private lemma q8530_phaseB_inv
    (q ζ : ℂ) (m : ℤ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    (shiftPhase q 1 m *
        shiftPhase q ζ m *
        shiftPhase q (ζ ^ 2) m)⁻¹ =
      (-1 : ℂ) ^ m *
        (ζ ^ (-3 : ℤ)) ^ m *
        q ^ (3 * m * (m + 1) / 2) := by
  have hs := q8530_negOne_zpow_sq m
  rw [mul_inv, mul_inv, q8530_shiftPhase_inv, q8530_shiftPhase_inv, q8530_shiftPhase_inv,
    ← q8530_q_tri_cube q hq0 m, ← q8530_zeta_phase_B ζ hzeta0 m]
  simp only [one_zpow]
  linear_combination ((-1 : ℂ) ^ m * q ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) / 2) *
    q ^ (m * (m + 1) / 2) * ζ ^ (-m) * (ζ ^ (2 : ℕ)) ^ (-m)) * hs
private lemma q8530_phaseA_inv
    (q ζ : ℂ) (m : ℤ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    (shiftPhase q (ζ ^ 2) (-m - 1) *
        shiftPhase q ζ (-m - 1) *
        (-shiftPhase q 1 (-m - 1)))⁻¹ =
      ζ ^ 3 *
        ((-1 : ℂ) ^ m *
          (ζ ^ (3 : ℕ)) ^ m *
          q ^ (3 * m * (m + 1) / 2)) := by
  calc
    (shiftPhase q (ζ ^ 2) (-m - 1) *
        shiftPhase q ζ (-m - 1) *
        (-shiftPhase q 1 (-m - 1)))⁻¹ =
      -((shiftPhase q 1 (-m - 1) *
          shiftPhase q ζ (-m - 1) *
          shiftPhase q (ζ ^ 2) (-m - 1))⁻¹) := by
            simp only [mul_inv_rev, inv_neg]
            ring
    _ =
      -(((-1 : ℂ) ^ (-m - 1) *
        (ζ ^ (-3 : ℤ)) ^ (-m - 1) *
        q ^ (3 * (-m - 1) * ((-m - 1) + 1) / 2))) := by
          rw [q8530_phaseB_inv q ζ (-m - 1) hq0 hzeta0]
    _ =
      ζ ^ 3 *
        ((-1 : ℂ) ^ m *
          (ζ ^ (3 : ℕ)) ^ m *
          q ^ (3 * m * (m + 1) / 2)) := by
          rw [q8530_negOne_zpow_reflect,
            q8530_zeta_neg3_reflect ζ hzeta0 m,
            q8530_q_phase_reflect]
          ring

private lemma q8530_phaseC_inv
    (q ζ : ℂ) (m : ℤ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    (shiftPhase q ζ (-m - 1) *
        shiftPhase q 1 m *
        shiftPhase q ζ m)⁻¹ =
      (-ζ) *
        ((-1 : ℂ) ^ m *
          q ^ (3 * m * (m + 1) / 2)) := by
  have hs := q8530_negOne_zpow_sq m
  have hz := q8530_zeta_reflect_product ζ hzeta0 m
  have hT : q ^ ((-m - 1) * ((-m - 1) + 1) / 2) = q ^ (m * (m + 1) / 2) := by
    congr 1
    rw [show (-m - 1) * ((-m - 1) + 1) = m * (m + 1) by ring]
  rw [mul_inv, mul_inv, q8530_shiftPhase_inv, q8530_shiftPhase_inv, q8530_shiftPhase_inv,
    q8530_negOne_zpow_reflect, hT, ← q8530_q_tri_cube q hq0 m]
  simp only [one_zpow]
  linear_combination
    (-((-1 : ℂ) ^ m * q ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) / 2) *
      (ζ ^ (-m) * ζ ^ (-(-m - 1))))) * hs +
    (-((-1 : ℂ) ^ m * q ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) / 2) *
      q ^ (m * (m + 1) / 2))) * hz
/-- Generic Lagrange-coefficient identity at a Watson pole (coordinator sprint). -/
private lemma q8530_lagrange_generic (q ζ : ℂ) (N : ℕ) (hN : 0 < N) (m : ℤ)
    (hm : m ∈ window N) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (K : WatsonPoleKind)
    (R : ℂ → ℂ) (hR : ContinuousAt R 1)
    (hden : ∀ t : ℂ, t ≠ 0 →
      finiteSix q (paramsDen q ζ (watsonPoleNode q ζ (K, m) * t)) N = (1 - t) * R t) :
    -(watsonNumeratorPoly q ζ N).eval (watsonPoleNode q ζ (K, m)) *
      Lagrange.nodalWeight (watsonPoleSet N) (watsonPoleNode q ζ) (K, m) /
      watsonPoleNode q ζ (K, m) =
    finiteSix q (paramsNum q ζ) N * (R 1)⁻¹ := by
  set n := watsonPoleNode q ζ (K, m) with hn_def
  have hi : (K, m) ∈ watsonPoleSet N := by
    unfold watsonPoleSet
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩
  have hn0 : n ≠ 0 := watsonPoleNode_ne_zero q ζ N hq0 hzeta0 (K, m) hi
  have hsc : watsonScale q N ≠ 0 := by
    unfold watsonScale
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)
  set P : ℂ → ℂ := fun t => ∏ j ∈ (watsonPoleSet N).erase (K, m), (n * t - watsonPoleNode q ζ j) with hP
  have hPc : ContinuousAt P 1 := by
    apply Continuous.continuousAt
    exact continuous_finset_prod _ (fun j _ => (continuous_const.mul continuous_id).sub
      continuous_const)
  -- key identity for t ≠ 0, t ≠ 1
  have hkey : ∀ t : ℂ, t ≠ 0 → t ≠ 1 →
      (n * t) ^ (3 * N) * R t = -(watsonScale q N) * n * P t := by
    intro t ht0 ht1
    have hz : n * t ≠ 0 := mul_ne_zero hn0 ht0
    have hc := finiteSix_paramsDen_eq_nodal_cleared q ζ (n * t) N hN hq0 hzeta0 hz
    rw [hden t ht0, Lagrange.eval_nodal, ← Finset.mul_prod_erase (watsonPoleSet N) _ hi] at hc
    rw [← hn_def] at hc
    have h1t : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have : (1 - t) * ((n * t) ^ (3 * N) * R t) =
        (1 - t) * (-(watsonScale q N) * n * P t) := by
      rw [hP]
      linear_combination hc
    exact mul_left_cancel₀ h1t this
  have hlim : (n * 1) ^ (3 * N) * R 1 = -(watsonScale q N) * n * P 1 := by
    have hA : ContinuousAt (fun t : ℂ => (n * t) ^ (3 * N) * R t) 1 :=
      ((continuousAt_const.mul continuousAt_id).pow _).mul hR
    have hB : ContinuousAt (fun t : ℂ => -(watsonScale q N) * n * P t) 1 :=
      continuousAt_const.mul hPc
    have hev : (fun t : ℂ => (n * t) ^ (3 * N) * R t) =ᶠ[nhdsWithin 1 {1}ᶜ]
        (fun t : ℂ => -(watsonScale q N) * n * P t) := by
      have h0 : ∀ᶠ t in nhdsWithin (1 : ℂ) {1}ᶜ, t ≠ 0 :=
        (continuousAt_id.eventually_ne (one_ne_zero)).filter_mono nhdsWithin_le_nhds
      have h1 : ∀ᶠ t in nhdsWithin (1 : ℂ) {1}ᶜ, t ≠ 1 := self_mem_nhdsWithin
      filter_upwards [h0, h1] with t ht0 ht1 using hkey t ht0 ht1
    exact tendsto_nhds_unique
      ((hA.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hB.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [mul_one] at hlim
  have hP1 : P 1 = ∏ j ∈ (watsonPoleSet N).erase (K, m), (n - watsonPoleNode q ζ j) := by
    simp [hP]
  have hW : Lagrange.nodalWeight (watsonPoleSet N) (watsonPoleNode q ζ) (K, m) = (P 1)⁻¹ := by
    rw [hP1, Lagrange.nodalWeight, Finset.prod_inv_distrib]
  have hR1 : R 1 = -(watsonScale q N) * n * P 1 * (n ^ (3 * N))⁻¹ := by
    have hpow : n ^ (3 * N) ≠ 0 := pow_ne_zero _ hn0
    field_simp
    linear_combination hlim
  rw [hW, hR1]
  unfold watsonNumeratorPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [mul_inv, inv_inv, neg_mul, inv_neg, div_eq_mul_inv]
  field_simp

lemma lagrangeCoeffA_eq_coeffA (q ζ : ℂ) (N : ℕ) (hN : 0 < N) (m : ℤ)
    (hm : m ∈ window N) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    -(watsonNumeratorPoly q ζ N).eval (watsonPoleNode q ζ (WatsonPoleKind.A, m)) *
      Lagrange.nodalWeight (watsonPoleSet N) (watsonPoleNode q ζ) (WatsonPoleKind.A, m) /
      watsonPoleNode q ζ (WatsonPoleKind.A, m) = coeffA q ζ N m := by
  rw [q8530_lagrange_generic q ζ N hN m hm hq0 hzeta0 WatsonPoleKind.A (q8530_regA q ζ N m)
    (q8530_regA_continuousAt_one q ζ N m hzeta0)
    (fun t ht => q8530_regA_den q ζ N m hm hq0 hzeta0 t ht),
    q8530_regA_one q ζ N m hm hq0 hzeta0, mul_inv, q8530_phaseA_inv q ζ m hq0 hzeta0]
  unfold coeffA
  rw [q8530_rhoA_eq_num_div_den q ζ N m hq0 hzeta0 hm]
  ring
lemma lagrangeCoeffB_eq_coeffB (q ζ : ℂ) (N : ℕ) (hN : 0 < N) (m : ℤ)
    (hm : m ∈ window N) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    -(watsonNumeratorPoly q ζ N).eval (watsonPoleNode q ζ (WatsonPoleKind.B, m)) *
      Lagrange.nodalWeight (watsonPoleSet N) (watsonPoleNode q ζ) (WatsonPoleKind.B, m) /
      watsonPoleNode q ζ (WatsonPoleKind.B, m) = coeffB q ζ N m := by
  rw [q8530_lagrange_generic q ζ N hN m hm hq0 hzeta0 WatsonPoleKind.B (q8530_regB q ζ N m)
    (q8530_regB_continuousAt_one q ζ N m hzeta0)
    (fun t ht => q8530_regB_den q ζ N m hm hq0 hzeta0 t ht),
    q8530_regB_one q ζ N m hm hq0 hzeta0, mul_inv, q8530_phaseB_inv q ζ m hq0 hzeta0]
  unfold coeffB
  rw [q8530_rhoB_eq_num_div_den q ζ N m hq0 hzeta0 hm]
  ring
lemma lagrangeCoeffC_eq_coeffC (q ζ : ℂ) (N : ℕ) (hN : 0 < N) (m : ℤ)
    (hm : m ∈ window N) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) :
    -(watsonNumeratorPoly q ζ N).eval (watsonPoleNode q ζ (WatsonPoleKind.C, m)) *
      Lagrange.nodalWeight (watsonPoleSet N) (watsonPoleNode q ζ) (WatsonPoleKind.C, m) /
      watsonPoleNode q ζ (WatsonPoleKind.C, m) = coeffC q ζ N m := by
  rw [q8530_lagrange_generic q ζ N hN m hm hq0 hzeta0 WatsonPoleKind.C (q8530_regC q ζ N m)
    (q8530_regC_continuousAt_one q ζ N m hzeta0)
    (fun t ht => q8530_regC_den q ζ N m hm hq0 hzeta0 t ht),
    q8530_regC_one q ζ N m hm hq0 hzeta0, mul_inv, q8530_phaseC_inv q ζ m hq0 hzeta0]
  unfold coeffC
  rw [q8530_rhoC_eq_num_div_den q ζ N m hq0 hzeta0 hm]
  ring
lemma sigmaTerm_shift_identity (q ζ z : ℂ) (N : ℕ) (m : ℤ)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hm : m ∈ window N) :
    -- termA/B/C are exactly the SigmaTerm forms needed
    termA q ζ z m = ζ ^ 3 * SigmaTerm (z * ζ) (ζ ^ 3) q m ∧
    termB q ζ z m = SigmaTerm (z / ζ) (ζ ^ (-3 : ℤ)) q m ∧
    termC q ζ z m = -ζ * SigmaTerm z 1 q m := by
  simp [termA, termB, termC]

/-! ### FinitePF skeleton using the 6 lemmas -/

private lemma q8673_watsonNumeratorPoly_degree_lt
    (q ζ : ℂ) (N : ℕ) (hN : 0 < N) :
    (watsonNumeratorPoly q ζ N).degree <
      ((watsonPoleSet N).card : WithBot ℕ) := by
  unfold watsonNumeratorPoly
  rw [watsonPoleSet_card]
  calc _ ≤ ((3 * N : ℕ) : WithBot ℕ) := Polynomial.degree_C_mul_X_pow_le _ _
    _ < ((6 * N : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 3 * N < 6 * N)
private lemma q8673_z_not_watsonPoleNode
    (q ζ z : ℂ) (N : ℕ)
    (hpoles : ∀ m : ℤ,
      z ≠ ζ * q ^ m ∧
      z ≠ q ^ m / ζ ∧
      z ≠ q ^ m ∧
      z * ζ ≠ q ^ m) :
    ∀ i ∈ watsonPoleSet N, z ≠ watsonPoleNode q ζ i := by
  rintro ⟨k, m⟩ _
  cases k with
  | A =>
      simpa only [watsonPoleNode] using
        (hpoles (-m)).2.1
  | B =>
      simpa only [watsonPoleNode] using
        (hpoles (-m)).1
  | C =>
      simpa only [watsonPoleNode] using
        (hpoles (-m)).2.2.1

private lemma q8673_denomA
    (q ζ z : ℂ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (m : ℤ) :
    1 - z / watsonPoleNode q ζ (WatsonPoleKind.A, m) =
      1 - (z * ζ) * q ^ m := by
  simp only [watsonPoleNode]
  rw [zpow_neg]
  field_simp [zpow_ne_zero m hq0, hzeta0]
  <;> ring

private lemma q8673_denomB
    (q ζ z : ℂ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (m : ℤ) :
    1 - z / watsonPoleNode q ζ (WatsonPoleKind.B, m) =
      1 - (z / ζ) * q ^ m := by
  simp only [watsonPoleNode]
  rw [zpow_neg]
  field_simp [zpow_ne_zero m hq0, hzeta0]
  <;> ring

private lemma q8673_denomC
    (q ζ z : ℂ) (hq0 : q ≠ 0) (m : ℤ) :
    1 - z / watsonPoleNode q ζ (WatsonPoleKind.C, m) =
      1 - z * q ^ m := by
  simp only [watsonPoleNode]
  rw [zpow_neg]
  field_simp [zpow_ne_zero m hq0]
  <;> ring

private lemma q8673_sum_kind
    (f : WatsonPoleKind → ℂ) :
    (∑ k : WatsonPoleKind, f k) =
      f .A + f .B + f .C := by
  have hu :
      (Finset.univ : Finset WatsonPoleKind) =
        {.A, .B, .C} := by
    decide
  rw [hu]
  simp [add_assoc]

private lemma q8673_sum_watson_poles
    (N : ℕ) (f : WatsonPoleKind × ℤ → ℂ) :
    (∑ i ∈ watsonPoleSet N, f i) =
      (∑ m ∈ window N, f (WatsonPoleKind.A, m)) +
      (∑ m ∈ window N, f (WatsonPoleKind.B, m)) +
      (∑ m ∈ window N, f (WatsonPoleKind.C, m)) := by
  classical
  calc
    (∑ i ∈ watsonPoleSet N, f i) =
        ∑ k : WatsonPoleKind, ∑ m ∈ window N, f (k, m) := by
      first | exact (Finset.sum_product (Finset.univ : Finset WatsonPoleKind) (window N) f)
            | (have hsimpa_aux := (Finset.sum_product (Finset.univ : Finset WatsonPoleKind) (window N) f); simp only [watsonPoleSet] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (Finset.sum_product (Finset.univ : Finset WatsonPoleKind) (window N) f); simp only [watsonPoleSet] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta watsonPoleSet; simpa only [watsonPoleSet] using (Finset.sum_product (Finset.univ : Finset WatsonPoleKind) (window N) f))
            | simpa only [watsonPoleSet] using (Finset.sum_product (Finset.univ : Finset WatsonPoleKind) (window N) f)
    _ =
        (∑ m ∈ window N, f (WatsonPoleKind.A, m)) +
        (∑ m ∈ window N, f (WatsonPoleKind.B, m)) +
        (∑ m ∈ window N, f (WatsonPoleKind.C, m)) :=
      q8673_sum_kind
        (fun k : WatsonPoleKind =>
          ∑ m ∈ window N, f (k, m))
theorem FinitePF_proof_skeleton (q ζ z : ℂ) (N : ℕ) (hN : 0 < N)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hzq : ∀ r : ℤ, ζ ≠ q ^ r)
    (hzq2 : ∀ r : ℤ, ζ ^ 2 ≠ q ^ r)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧
      z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    F_N ζ q z N =
      (∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
      (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m) +
      (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m) := by
  classical

  have hinj :
      Set.InjOn (watsonPoleNode q ζ)
        (watsonPoleSet N : Set (WatsonPoleKind × ℤ)) :=
    watsonPoleNode_inj q ζ N hq hq0 hzeta0 hzq hzq2

  have hdeg :
      (watsonNumeratorPoly q ζ N).degree <
        ((watsonPoleSet N).card : WithBot ℕ) :=
    q8673_watsonNumeratorPoly_degree_lt q ζ N hN

  have hr0 :
      ∀ i ∈ watsonPoleSet N, watsonPoleNode q ζ i ≠ 0 :=
    watsonPoleNode_ne_zero q ζ N hq0 hzeta0

  have hz :
      ∀ i ∈ watsonPoleSet N, z ≠ watsonPoleNode q ζ i :=
    q8673_z_not_watsonPoleNode q ζ z N hpoles

  have hpf :=
    normalized_partial_fractions
      (watsonPoleSet N)
      (watsonPoleNode q ζ)
      (watsonNumeratorPoly q ζ N)
      hinj hdeg hr0 z hz

  have hA :
      (∑ m ∈ window N,
        (-(watsonNumeratorPoly q ζ N).eval
              (watsonPoleNode q ζ (WatsonPoleKind.A, m)) *
            Lagrange.nodalWeight
              (watsonPoleSet N) (watsonPoleNode q ζ)
              (WatsonPoleKind.A, m) /
            watsonPoleNode q ζ (WatsonPoleKind.A, m)) /
          (1 - z /
            watsonPoleNode q ζ (WatsonPoleKind.A, m))) =
        ∑ m ∈ window N,
          rhoA q ζ N m * termA q ζ z m := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [
      lagrangeCoeffA_eq_coeffA q ζ N hN m hm hq0 hzeta0,
      q8673_denomA q ζ z hq0 hzeta0 m,
      coeffA_div q ζ z N m
    ]

  have hB :
      (∑ m ∈ window N,
        (-(watsonNumeratorPoly q ζ N).eval
              (watsonPoleNode q ζ (WatsonPoleKind.B, m)) *
            Lagrange.nodalWeight
              (watsonPoleSet N) (watsonPoleNode q ζ)
              (WatsonPoleKind.B, m) /
            watsonPoleNode q ζ (WatsonPoleKind.B, m)) /
          (1 - z /
            watsonPoleNode q ζ (WatsonPoleKind.B, m))) =
        ∑ m ∈ window N,
          rhoB q ζ N m * termB q ζ z m := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [
      lagrangeCoeffB_eq_coeffB q ζ N hN m hm hq0 hzeta0,
      q8673_denomB q ζ z hq0 hzeta0 m,
      coeffB_div q ζ z N m
    ]

  have hC :
      (∑ m ∈ window N,
        (-(watsonNumeratorPoly q ζ N).eval
              (watsonPoleNode q ζ (WatsonPoleKind.C, m)) *
            Lagrange.nodalWeight
              (watsonPoleSet N) (watsonPoleNode q ζ)
              (WatsonPoleKind.C, m) /
            watsonPoleNode q ζ (WatsonPoleKind.C, m)) /
          (1 - z /
            watsonPoleNode q ζ (WatsonPoleKind.C, m))) =
        ∑ m ∈ window N,
          rhoC q ζ N m * termC q ζ z m := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [
      lagrangeCoeffC_eq_coeffC q ζ N hN m hm hq0 hzeta0,
      q8673_denomC q ζ z hq0 m,
      coeffC_div q ζ z N m
    ]

  calc
    F_N ζ q z N =
        (watsonNumeratorPoly q ζ N).eval z /
          (Lagrange.nodal
            (watsonPoleSet N)
            (watsonPoleNode q ζ)).eval z :=
      F_N_as_nodal_ratio q ζ z N hN hq0 hzeta0 hz0

    _ =
        ∑ i ∈ watsonPoleSet N,
          (-(watsonNumeratorPoly q ζ N).eval
                (watsonPoleNode q ζ i) *
              Lagrange.nodalWeight
                (watsonPoleSet N) (watsonPoleNode q ζ) i /
              watsonPoleNode q ζ i) /
            (1 - z / watsonPoleNode q ζ i) :=
      hpf

    _ =
        (∑ m ∈ window N,
          (-(watsonNumeratorPoly q ζ N).eval
                (watsonPoleNode q ζ (WatsonPoleKind.A, m)) *
              Lagrange.nodalWeight
                (watsonPoleSet N) (watsonPoleNode q ζ)
                (WatsonPoleKind.A, m) /
              watsonPoleNode q ζ (WatsonPoleKind.A, m)) /
            (1 - z /
              watsonPoleNode q ζ (WatsonPoleKind.A, m))) +
        (∑ m ∈ window N,
          (-(watsonNumeratorPoly q ζ N).eval
                (watsonPoleNode q ζ (WatsonPoleKind.B, m)) *
              Lagrange.nodalWeight
                (watsonPoleSet N) (watsonPoleNode q ζ)
                (WatsonPoleKind.B, m) /
              watsonPoleNode q ζ (WatsonPoleKind.B, m)) /
            (1 - z /
              watsonPoleNode q ζ (WatsonPoleKind.B, m))) +
        (∑ m ∈ window N,
          (-(watsonNumeratorPoly q ζ N).eval
                (watsonPoleNode q ζ (WatsonPoleKind.C, m)) *
              Lagrange.nodalWeight
                (watsonPoleSet N) (watsonPoleNode q ζ)
                (WatsonPoleKind.C, m) /
              watsonPoleNode q ζ (WatsonPoleKind.C, m)) /
            (1 - z /
              watsonPoleNode q ζ (WatsonPoleKind.C, m))) := by
      simpa using
        (q8673_sum_watson_poles N
          (fun i =>
            (-(watsonNumeratorPoly q ζ N).eval
                  (watsonPoleNode q ζ i) *
                Lagrange.nodalWeight
                  (watsonPoleSet N) (watsonPoleNode q ζ) i /
                watsonPoleNode q ζ i) /
              (1 - z / watsonPoleNode q ζ i)))

    _ =
        (∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
        (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m) +
        (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m) := by
      rw [hA, hB, hC]

/-! ### Limit step: N → ∞ -/

/-- The product side of the Watson identity. -/
noncomputable def productSide (q ζ z : ℂ) : ℂ :=
  (qPochhammerInfinity ζ q * qPochhammerInfinity (q / ζ) q *
   qPochhammerInfinity (ζ ^ 2) q * qPochhammerInfinity (q / (ζ ^ 2)) q *
   qPochhammerInfinity q q * qPochhammerInfinity q q) /
  (qPochhammerInfinity (z / ζ) q * qPochhammerInfinity (q * ζ / z) q *
   qPochhammerInfinity z q * qPochhammerInfinity (q / z) q *
   qPochhammerInfinity (z * ζ) q * qPochhammerInfinity (q / (z * ζ)) q)

/-- The sum side of the Watson identity. -/
noncomputable def sumSide (q ζ z : ℂ) : ℂ :=
  ζ ^ 3 * Sigma (z * ζ) (ζ ^ 3) q +
  Sigma (z / ζ) (ζ ^ (-3 : ℤ)) q -
  ζ * ratioInfinity q ζ * Sigma z 1 q

/-! ### Denominator nonzero lemmas for F_N_limit -/

/-- From hpoles, the infinite q-Pochhammer (z/ζ; q)_inf is nonzero. -/
lemma qPoch_z_div_zeta_ne_zero (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    qPochhammerInfinity (z / ζ) q ≠ 0 := by
  -- Each factor 1 - (z/ζ) * q^k is nonzero
  -- (if (z/ζ) * q^k = 1, then z = ζ * q^(-k), contradicting hpoles)
  apply RNotes.qPochhammerInfinity_ne_zero (z / ζ) q hq
  intro k
  intro h
  -- If 1 - (z/ζ) * q^k = 0, then (z/ζ) * q^k = 1
  have h1 : z / ζ * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  -- This means z = ζ * q^(-k)
  have h2 : z = ζ * q ^ (-(k : ℤ)) := by
    calc
      z = ζ * (z / ζ) := by field_simp [hzeta0]
      _ = ζ * (1 / q ^ k) := by
        have h3 : z / ζ = 1 / q ^ k := by
          field_simp [hq0] at h1 ⊢
          <;> ring_nf at h1 ⊢ <;> simp_all
        rw [h3]
      _ = ζ * q ^ (-(k : ℤ)) := by
        simp [zpow_neg, zpow_ofNat]
        <;> field_simp [hq0]
  -- But hpoles says z ≠ ζ * q^m for all m
  have h3 := hpoles (-(k : ℤ))
  have h4 := h3.1
  have h5 : z = ζ * q ^ (-(k : ℤ)) := by rw [h2]
  exact h4 h5

/-- From hpoles, the infinite q-Pochhammer (q*ζ/z; q)_inf is nonzero. -/
lemma qPoch_q_mul_zeta_div_z_ne_zero (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    qPochhammerInfinity (q * ζ / z) q ≠ 0 := by
  -- Each factor 1 - (q*ζ/z) * q^k is nonzero
  -- (if (q*ζ/z) * q^k = 1, then z = ζ * q^(k+1), contradicting hpoles)
  apply RNotes.qPochhammerInfinity_ne_zero (q * ζ / z) q hq
  intro k
  intro h
  have h1 : q * ζ / z * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  have h2 : z = ζ * q ^ (k + 1 : ℕ) := by
    have h3 : q * ζ / z = 1 / q ^ k := by
      field_simp [hq0] at h1 ⊢
      <;> ring_nf at h1 ⊢ <;> simp_all
    calc
      z = (q * ζ) / (q * ζ / z) := by field_simp [hq0, hzeta0, hz0]
      _ = (q * ζ) / (1 / q ^ k) := by rw [h3]
      _ = q * ζ * q ^ k := by field_simp [hq0]
      _ = ζ * q ^ (k + 1 : ℕ) := by ring_nf
  -- But hpoles says z ≠ ζ * q^m for all m
  have h5 : z ≠ ζ * q ^ (k + 1 : ℤ) := (hpoles (k + 1 : ℤ)).1
  have h6 : z = ζ * q ^ (k + 1 : ℤ) := by
    rw [h2]
    norm_cast
  exact h5 h6

/-- From hpoles, the infinite q-Pochhammer (z; q)_inf is nonzero. -/
lemma qPoch_z_ne_zero (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    qPochhammerInfinity z q ≠ 0 := by
  -- Each factor 1 - z * q^k is nonzero
  -- (if z * q^k = 1, then z = q^(-k), contradicting hpoles)
  apply RNotes.qPochhammerInfinity_ne_zero z q hq
  intro k
  intro h
  have h1 : z * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  have h2 : z = q ^ (-(k : ℤ)) := by
    calc
      z = 1 / q ^ k := by
        field_simp [hq0] at h1 ⊢
        <;> simp_all
      _ = q ^ (-(k : ℤ)) := by
        simp [zpow_neg, zpow_ofNat]
        <;> field_simp [hq0]
  -- But hpoles says z ≠ q^m for all m
  have h4 : z ≠ q ^ (-(k : ℤ)) := (hpoles (-(k : ℤ))).2.2.1
  have h5 : z = q ^ (-(k : ℤ)) := by rw [h2]
  exact h4 h5

/-- From hpoles, the infinite q-Pochhammer (q/z; q)_inf is nonzero. -/
lemma qPoch_q_div_z_ne_zero (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    qPochhammerInfinity (q / z) q ≠ 0 := by
  -- Each factor 1 - (q/z) * q^k is nonzero
  -- (if (q/z) * q^k = 1, then z = q^(k+1), contradicting hpoles)
  apply RNotes.qPochhammerInfinity_ne_zero (q / z) q hq
  intro k
  intro h
  have h1 : q / z * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  have h2 : z = q ^ (k + 1 : ℕ) := by
    have h3 : q / z = 1 / q ^ k := by
      field_simp [hq0] at h1 ⊢
      <;> ring_nf at h1 ⊢ <;> simp_all
    calc
      z = q / (q / z) := by field_simp [hq0, hz0]
      _ = q / (1 / q ^ k) := by rw [h3]
      _ = q * q ^ k := by field_simp [hq0]
      _ = q ^ (k + 1 : ℕ) := by ring_nf
  -- But hpoles says z ≠ q^m for all m
  have h5 : z ≠ q ^ (k + 1 : ℤ) := (hpoles (k + 1 : ℤ)).2.2.1
  have h6 : z = q ^ (k + 1 : ℤ) := by
    rw [h2]
    norm_cast
  exact h5 h6

/-- From hpoles, the infinite q-Pochhammer (z*ζ; q)_inf is nonzero. -/
lemma qPoch_z_mul_zeta_ne_zero (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    qPochhammerInfinity (z * ζ) q ≠ 0 := by
  -- Each factor 1 - (z*ζ) * q^k is nonzero
  -- (if (z*ζ) * q^k = 1, then z*ζ = q^(-k), contradicting hpoles)
  apply RNotes.qPochhammerInfinity_ne_zero (z * ζ) q hq
  intro k
  intro h
  have h1 : z * ζ * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  have h2 : z * ζ = q ^ (-(k : ℤ)) := by
    calc
      z * ζ = 1 / q ^ k := by
        field_simp [hq0] at h1 ⊢
        <;> simp_all
      _ = q ^ (-(k : ℤ)) := by
        simp [zpow_neg, zpow_ofNat]
        <;> field_simp [hq0]
  -- But hpoles says z*ζ ≠ q^m for all m
  have h4 : z * ζ ≠ q ^ (-(k : ℤ)) := (hpoles (-(k : ℤ))).2.2.2
  have h5 : z * ζ = q ^ (-(k : ℤ)) := by rw [h2]
  exact h4 h5

/-- From hpoles, the infinite q-Pochhammer (q/(z*ζ); q)_inf is nonzero. -/
lemma qPoch_q_div_z_mul_zeta_ne_zero (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    qPochhammerInfinity (q / (z * ζ)) q ≠ 0 := by
  -- Each factor 1 - (q/(z*ζ)) * q^k is nonzero
  -- (if (q/(z*ζ)) * q^k = 1, then z*ζ = q^(k+1), contradicting hpoles)
  apply RNotes.qPochhammerInfinity_ne_zero (q / (z * ζ)) q hq
  intro k
  intro h
  have h1 : q / (z * ζ) * q ^ k = 1 := by
    simp [RNotes.qPochhammerFactor, sub_eq_add_neg, add_eq_zero_iff_eq_neg] at h
    simp_all
  have h2 : z * ζ = q ^ (k + 1 : ℕ) := by
    have h3 : q / (z * ζ) = 1 / q ^ k := by
      field_simp [hq0] at h1 ⊢
      <;> ring_nf at h1 ⊢ <;> simp_all
    calc
      z * ζ = q / (q / (z * ζ)) := by field_simp [hq0, hzeta0, hz0]
      _ = q / (1 / q ^ k) := by rw [h3]
      _ = q * q ^ k := by field_simp [hq0]
      _ = q ^ (k + 1 : ℕ) := by ring_nf
  -- But hpoles says z*ζ ≠ q^m for all m
  have h5 : z * ζ ≠ q ^ (k + 1 : ℤ) := (hpoles (k + 1 : ℤ)).2.2.2
  have h6 : z * ζ = q ^ (k + 1 : ℤ) := by
    rw [h2]
    norm_cast
  exact h5 h6

/-! ### F_N_limit using the denominator nonzero lemmas -/

/-- F_N converges to the product side as N → ∞. -/
lemma F_N_limit (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    Filter.Tendsto (fun N : ℕ => F_N ζ q z N) Filter.atTop
      (nhds (productSide q ζ z)) := by
  dsimp [F_N, productSide]
  -- Each finiteQPoch converges to qPochhammerInfinity
  have h1 := tendsto_finiteQPoch_atTop ζ q hq
  have h2 := tendsto_finiteQPoch_atTop (q / ζ) q hq
  have h3 := tendsto_finiteQPoch_atTop (ζ ^ 2) q hq
  have h4 := tendsto_finiteQPoch_atTop (q / ζ ^ 2) q hq
  have h5 := tendsto_finiteQPoch_atTop q q hq
  have h6 := tendsto_finiteQPoch_atTop (z / ζ) q hq
  have h7 := tendsto_finiteQPoch_atTop (q * ζ / z) q hq
  have h8 := tendsto_finiteQPoch_atTop z q hq
  have h9 := tendsto_finiteQPoch_atTop (q / z) q hq
  have h10 := tendsto_finiteQPoch_atTop (z * ζ) q hq
  have h11 := tendsto_finiteQPoch_atTop (q / (z * ζ)) q hq
  -- Use continuity of multiplication and division
  have hnum := h1.mul h2 |>.mul h3 |>.mul h4 |>.mul h5 |>.mul h5
  have hden := h6.mul h7 |>.mul h8 |>.mul h9 |>.mul h10 |>.mul h11
  -- Denominator limit is nonzero (each factor is nonzero by the helper lemmas)
  have hden_lim_ne_zero : qPochhammerInfinity (z / ζ) q * qPochhammerInfinity (q * ζ / z) q *
      qPochhammerInfinity z q * qPochhammerInfinity (q / z) q *
      qPochhammerInfinity (z * ζ) q * qPochhammerInfinity (q / (z * ζ)) q ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero
          · apply mul_ne_zero
            · exact qPoch_z_div_zeta_ne_zero q ζ z hq hq0 hzeta0 hz0 hpoles
            · exact qPoch_q_mul_zeta_div_z_ne_zero q ζ z hq hq0 hzeta0 hz0 hpoles
          · exact qPoch_z_ne_zero q ζ z hq hq0 hzeta0 hz0 hpoles
        · exact qPoch_q_div_z_ne_zero q ζ z hq hq0 hzeta0 hz0 hpoles
      · exact qPoch_z_mul_zeta_ne_zero q ζ z hq hq0 hzeta0 hz0 hpoles
    · exact qPoch_q_div_z_mul_zeta_ne_zero q ζ z hq hq0 hzeta0 hz0 hpoles
  exact hnum.div hden hden_lim_ne_zero

/-! ### Helper lemmas for RHS_limit -/

/-- The bilateral sum of termA converges. -/
lemma termA_summable (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    Summable (fun m : ℤ => termA q ζ z m) := by
  dsimp [termA]
  -- termA = ζ^3 * SigmaTerm (z*ζ) (ζ^3) q m
  -- Use SigmaTerm_summable with u = z*ζ, v = ζ^3
  have hu0 : z * ζ ≠ 0 := mul_ne_zero hz0 hzeta0
  have hv0 : ζ ^ 3 ≠ 0 := pow_ne_zero 3 hzeta0
  have hu : ∀ n : ℤ, z * ζ * q ^ n ≠ 1 := by
    intro n h
    have h1 := hpoles (-n)
    -- z*ζ*q^n ≠ 1 means z*ζ ≠ q^(-n), which is hpoles (-n).2.2.2
    have h2 := h1.2.2.2
    -- z * ζ ≠ q ^ (-n)
    have h3 : z * ζ = q ^ (-n) := by
      have h4 : z * ζ * q ^ n = 1 := h
      have h5 : z * ζ = 1 / q ^ n := by
        field_simp [hq0] at h4 ⊢
        <;> simp_all
      rw [h5]
      simp [zpow_neg, zpow_ofNat]
      <;> field_simp [hq0]
    exact h2 h3
  -- Get the summability
  have h_summable := SigmaTerm_summable (z * ζ) (ζ ^ 3) q hq hq0 hu0 hv0 hu
  -- Multiplication by constant preserves summability
  exact Summable.const_smul (ζ ^ 3) h_summable

/-- The bilateral sum of termB converges. -/
lemma termB_summable (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    Summable (fun m : ℤ => termB q ζ z m) := by
  dsimp [termB]
  -- termB = SigmaTerm (z/ζ) (ζ^(-3)) q m
  have hu0 : z / ζ ≠ 0 := div_ne_zero hz0 hzeta0
  have hv0 : ζ ^ (-3 : ℤ) ≠ 0 := zpow_ne_zero _ hzeta0
  have hu : ∀ n : ℤ, z / ζ * q ^ n ≠ 1 := by
    intro n h
    have h1 := hpoles (-n)
    -- z/ζ*q^n ≠ 1 means z/ζ ≠ q^(-n), i.e., z ≠ ζ*q^(-n)
    have h2 := h1.1
    -- z ≠ ζ * q ^ (-n)
    have h3 : z / ζ = q ^ (-n) := by
      have h4 : z / ζ * q ^ n = 1 := h
      have h5 : z / ζ = 1 / q ^ n := by
        field_simp [hq0] at h4 ⊢
        <;> simp_all
      rw [h5]
      simp [zpow_neg, zpow_ofNat]
      <;> field_simp [hq0]
    have h4 : z = ζ * q ^ (-n) := by
      calc
        z = ζ * (z / ζ) := by field_simp [hzeta0]
        _ = ζ * q ^ (-n) := by rw [h3]
    exact h2 h4
  exact SigmaTerm_summable (z / ζ) (ζ ^ (-3 : ℤ)) q hq hq0 hu0 hv0 hu

/-- The bilateral sum of termC converges. -/
lemma termC_summable (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    Summable (fun m : ℤ => termC q ζ z m) := by
  dsimp [termC]
  -- termC = -ζ * SigmaTerm z 1 q m
  have hu : ∀ n : ℤ, z * q ^ n ≠ 1 := by
    intro n h
    have h1 := hpoles (-n)
    -- z*q^n ≠ 1 means z ≠ q^(-n), which is hpoles (-n).2.2.1
    have h2 := h1.2.2.1
    -- z ≠ q ^ (-n)
    have h3 : z = q ^ (-n) := by
      have h4 : z * q ^ n = 1 := h
      have h5 : z = 1 / q ^ n := by
        field_simp [hq0] at h4 ⊢
        <;> simp_all
      rw [h5]
      simp [zpow_neg, zpow_ofNat]
      <;> field_simp [hq0]
    exact h2 h3
  -- Get the summability
  have h_summable := SigmaTerm_summable z 1 q hq hq0 hz0 (one_ne_zero : (1 : ℂ) ≠ 0) hu
  -- Multiplication by constant preserves summability
  exact Summable.const_smul (-ζ) h_summable

open scoped Topology BigOperators

/-- A zero factor makes every sufficiently long finite prefix zero. -/
lemma q8405_finite_zero_of_factor
    (a q : ℂ) {k N : ℕ}
    (hk : k < N)
    (hf : qPochhammerFactor a q k = 0) :
    finiteQPoch a q N = 0 := by
  rw [finiteQPoch_eq_qPochhammerFactor_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) hf

/-- A fixed integer shift followed by `toNat` remains cofinal. -/
lemma q8405_shift_tendsto (d : ℤ) :
    Tendsto (fun N : ℕ => ((N : ℤ) + d).toNat)
      atTop atTop := by
  refine tendsto_atTop_atTop.2 ?_
  intro K
  refine ⟨((K : ℤ) - d).toNat, ?_⟩
  intro N hN
  omega

/-- Reciprocal convergence, including the eventually-zero case.
This is not an application of continuity of inversion at zero. -/
lemma q8405_inv_finiteQPoch_tendsto
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => (finiteQPoch a q N)⁻¹)
      atTop (𝓝 ((qPochhammerInfinity a q)⁻¹)) := by
  classical
  by_cases ha : qPochhammerInfinity a q = 0
  · have hex : ∃ k : ℕ, qPochhammerFactor a q k = 0 := by
      by_contra h
      have hf : ∀ k : ℕ, qPochhammerFactor a q k ≠ 0 := by
        intro k hk
        exact h ⟨k, hk⟩
      exact (qPochhammerInfinity_ne_zero a q hq hf) ha
    obtain ⟨k, hk⟩ := hex
    have heq :
        (fun _ : ℕ => (0 : ℂ)) =ᶠ[atTop]
          (fun N : ℕ => (finiteQPoch a q N)⁻¹) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      have hz : finiteQPoch a q N = 0 :=
        q8405_finite_zero_of_factor a q (by omega) hk
      rw [hz, inv_zero]
    have hzero :
        Tendsto (fun N : ℕ => (finiteQPoch a q N)⁻¹)
          atTop (𝓝 (0 : ℂ)) :=
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)).congr' heq
    simpa only [ha, inv_zero] using hzero
  · exact (tendsto_finiteQPoch_atTop a q hq).inv₀ ha

lemma q8405_finiteSix_tendsto
    (q : ℂ) (a : Fin 6 → ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => finiteSix q a N)
      atTop (𝓝 (infiniteSix q a)) := by
  unfold finiteSix infiniteSix
  exact tendsto_finset_prod Finset.univ
    (fun i _ => tendsto_finiteQPoch_atTop (a i) q hq)

/-- This statement also covers vanishing numerator or denominator factors. -/
lemma q8405_correction_tendsto
    (q : ℂ) (b a : Fin 6 → ℂ) (d : Fin 6 → ℤ)
    (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => correction q b a d N)
      atTop (𝓝 (correctionLimit q b a)) := by
  have hinv :
      Tendsto
        (fun N : ℕ =>
          ∏ i : Fin 6,
            (finiteQPoch (a i) q ((N : ℤ) + d i).toNat)⁻¹)
        atTop
        (𝓝 (∏ i : Fin 6, (qPochhammerInfinity (a i) q)⁻¹)) := by
    apply tendsto_finset_prod Finset.univ
    intro i _
    exact (q8405_inv_finiteQPoch_tendsto (a i) q hq).comp
      (q8405_shift_tendsto (d i))
  simpa only [correction, correctionLimit] using
    (q8405_finiteSix_tendsto q b hq).mul hinv

lemma q8405_correctionLimit_eq_div
    (q : ℂ) (b a : Fin 6 → ℂ) :
    correctionLimit q b a = infiniteSix q b / infiniteSix q a := by
  simp only [correctionLimit, infiniteSix, div_eq_mul_inv,
    Finset.prod_inv_distrib]

lemma q8405_infiniteSix_paramsA (q ζ : ℂ) :
    infiniteSix q (paramsA q ζ) =
      infiniteSix q (paramsNum q ζ) := by
  simp [infiniteSix, paramsA, paramsNum, Fin.prod_univ_succ]
  <;> ring

/-- The unconditional A limit: do not replace the self-quotient by 1
without proving its denominator nonzero. -/
lemma q8405_rhoA_tendsto_self_div
    (q ζ : ℂ) (hq : ‖q‖ < 1) (m : ℤ) :
    Tendsto (fun N : ℕ => rhoA q ζ N m) atTop
      (𝓝 (infiniteSix q (paramsNum q ζ) /
        infiniteSix q (paramsNum q ζ))) := by
  simpa only [rhoA, q8405_correctionLimit_eq_div,
    q8405_infiniteSix_paramsA] using
    (q8405_correction_tendsto q (paramsNum q ζ)
      (paramsA q ζ) (offsetsA m) hq)

/-- The unconditional B limit. -/
lemma q8405_rhoB_tendsto_self_div
    (q ζ : ℂ) (hq : ‖q‖ < 1) (m : ℤ) :
    Tendsto (fun N : ℕ => rhoB q ζ N m) atTop
      (𝓝 (infiniteSix q (paramsNum q ζ) /
        infiniteSix q (paramsNum q ζ))) := by
  simpa only [rhoB, q8405_correctionLimit_eq_div,
    paramsB, paramsNum] using
    (q8405_correction_tendsto q (paramsNum q ζ)
      (paramsB q ζ) (offsetsB m) hq)

/-- C cancellation is valid even when one of its parameter products is zero.
The Euler product is the only factor known nonzero unconditionally. -/
lemma q8405_correctionLimit_C
    (q ζ : ℂ) (hq : ‖q‖ < 1) :
    correctionLimit q (paramsNum q ζ) (paramsC q ζ) =
      ratioInfinity q ζ := by
  classical
  have hqq : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  rw [q8405_correctionLimit_eq_div]
  by_cases hζ : qPochhammerInfinity ζ q = 0
  · simp [infiniteSix, paramsNum, paramsC, ratioInfinity,
      Fin.prod_univ_succ, hζ]
  by_cases hqζ : qPochhammerInfinity (q / ζ) q = 0
  · simp [infiniteSix, paramsNum, paramsC, ratioInfinity,
      Fin.prod_univ_succ, hqζ]
  simp [infiniteSix, paramsNum, paramsC, ratioInfinity,
    Fin.prod_univ_succ]
  <;> field_simp [hζ, hqζ, hqq]
  <;> ring

/-- Corrected A statement: the additional hypothesis is necessary. -/
lemma rhoA_tendsto_one
    (q ζ : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hnum : infiniteSix q (paramsNum q ζ) ≠ 0) (m : ℤ) :
    Tendsto (fun N : ℕ => rhoA q ζ N m) atTop (𝓝 1) := by
  simpa only [div_self hnum] using
    (q8405_rhoA_tendsto_self_div q ζ hq m)

/-- Corrected B statement: the additional hypothesis is necessary. -/
lemma rhoB_tendsto_one
    (q ζ : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hnum : infiniteSix q (paramsNum q ζ) ≠ 0) (m : ℤ) :
    Tendsto (fun N : ℕ => rhoB q ζ N m) atTop (𝓝 1) := by
  simpa only [div_self hnum] using
    (q8405_rhoB_tendsto_self_div q ζ hq m)

/-- Original C statement, with no additional hypothesis. -/
lemma rhoC_tendsto_ratioInfinity
    (q ζ : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (m : ℤ) :
    Tendsto (fun N : ℕ => rhoC q ζ N m)
      atTop (𝓝 (ratioInfinity q ζ)) := by
  simpa only [rhoC, q8405_correctionLimit_C q ζ hq] using
    (q8405_correction_tendsto q (paramsNum q ζ)
      (paramsC q ζ) (offsetsC m) hq)

/-- A direct adapter from the four non-Euler infinite-product nonvanishing facts. -/
lemma q8405_num_nonzero_of_four
    (q ζ : ℂ) (hq : ‖q‖ < 1)
    (h1 : qPochhammerInfinity ζ q ≠ 0)
    (h2 : qPochhammerInfinity (q / ζ) q ≠ 0)
    (h3 : qPochhammerInfinity (ζ ^ 2) q ≠ 0)
    (h4 : qPochhammerInfinity (q / ζ ^ 2) q ≠ 0) :
    infiniteSix q (paramsNum q ζ) ≠ 0 := by
  have hqq : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  simp [infiniteSix, paramsNum, Fin.prod_univ_succ,
    h1, h2, h3, h4, hqq]

/-! ### Uniform bounds for rhoA/rhoB/rhoC (Q8406) -/

/-- Uniform bound for `correction`, simultaneously in `N` and in the
integer offset function `d`.

The point is that each inverse finite q-Pochhammer prefix is a bounded
sequence in its natural-number index; therefore arbitrary `toNat` shifts
do not affect boundedness. -/
lemma q8406_correction_uniform_norm_bound
    (q : ℂ) (b a : Fin 6 → ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : Fin 6 → ℤ) (N : ℕ),
        ‖correction q b a d N‖ ≤ C := by
  classical

  -- The six-factor numerator is a convergent, hence bounded, sequence.
  obtain ⟨B, hB⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (q8405_finiteSix_tendsto q b hq)).exists_norm_le

  have hB' (N : ℕ) :
      ‖finiteSix q b N‖ ≤ B :=
    hB _ ⟨N, rfl⟩

  have hB0 : 0 ≤ B :=
    (norm_nonneg (finiteSix q b 0)).trans (hB' 0)

  -- Each inverse finite q-Pochhammer sequence is bounded in its whole
  -- natural-number index. Importantly, q8405_inv_finiteQPoch_tendsto
  -- is unconditional, so no nonvanishing hypothesis is needed here.
  have hInv :
      ∀ i : Fin 6, ∃ D : ℝ, ∀ n : ℕ,
        ‖(finiteQPoch (a i) q n)⁻¹‖ ≤ D := by
    intro i
    obtain ⟨D, hD⟩ :=
      (Metric.isBounded_range_of_tendsto _
        (q8405_inv_finiteQPoch_tendsto (a i) q hq)).exists_norm_le
    exact ⟨D, fun n => hD _ ⟨n, rfl⟩⟩

  let D : Fin 6 → ℝ := fun i => Classical.choose (hInv i)

  have hD :
      ∀ (i : Fin 6) (n : ℕ),
        ‖(finiteQPoch (a i) q n)⁻¹‖ ≤ D i := by
    intro i n
    exact (Classical.choose_spec (hInv i)) n

  have hD0 : ∀ i : Fin 6, 0 ≤ D i := by
    intro i
    exact
      (norm_nonneg ((finiteQPoch (a i) q 0)⁻¹)).trans
        (hD i 0)

  have hprodD0 : 0 ≤ ∏ i : Fin 6, D i :=
    Finset.prod_nonneg (fun i _ => hD0 i)

  refine
    ⟨B * ∏ i : Fin 6, D i,
      mul_nonneg hB0 hprodD0, ?_⟩

  intro d N

  simp only [correction, norm_mul, norm_prod]

  apply mul_le_mul (hB' N)
  · apply Finset.prod_le_prod
    · intro i _
      exact norm_nonneg _
    · intro i _
      exact hD i (((N : ℤ) + d i).toNat)
  · exact Finset.prod_nonneg (fun i _ => norm_nonneg _)
  · exact hB0

/-- Uniform bound for rhoA, simultaneously in N and m. -/
lemma q8406_rhoA_uniform_norm_bound
    (q ζ : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (m : ℤ), ‖rhoA q ζ N m‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    q8406_correction_uniform_norm_bound
      q (paramsNum q ζ) (paramsA q ζ) hq
  refine ⟨C, hC0, ?_⟩
  intro N m
  simpa only [rhoA] using hC (offsetsA m) N

/-- Uniform bound for rhoB, simultaneously in N and m. -/
lemma q8406_rhoB_uniform_norm_bound
    (q ζ : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (m : ℤ), ‖rhoB q ζ N m‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    q8406_correction_uniform_norm_bound
      q (paramsNum q ζ) (paramsB q ζ) hq
  refine ⟨C, hC0, ?_⟩
  intro N m
  simpa only [rhoB] using hC (offsetsB m) N

/-- Uniform bound for rhoC, simultaneously in N and m. -/
lemma q8406_rhoC_uniform_norm_bound
    (q ζ : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (m : ℤ), ‖rhoC q ζ N m‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    q8406_correction_uniform_norm_bound
      q (paramsNum q ζ) (paramsC q ζ) hq
  refine ⟨C, hC0, ?_⟩
  intro N m
  simpa only [rhoC] using hC (offsetsC m) N

/-! ### Q8409: RHS_limit using dominated convergence -/

open RNotes RNotes.Upstream Filter
open scoped Topology BigOperators

/-- Eventual window membership for each integer m. -/
lemma q8409_window_eventually (m : ℤ) :
    ∀ᶠ N : ℕ in atTop, m ∈ window N := by
  filter_upwards [eventually_ge_atTop (m.natAbs + 1)] with N hN
  simp only [window, Finset.mem_Ico]
  constructor <;> omega

/-- Dominated convergence for window sums with uniform bounds. -/
lemma q8409_window_sum_tendsto
    (w : ℕ → ℤ → ℂ) (t : ℤ → ℂ) (L : ℂ)
    (ht : Summable t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ N m, ‖w N m‖ ≤ C)
    (hw : ∀ m : ℤ, Tendsto (fun N : ℕ => w N m) atTop (𝓝 L)) :
    Tendsto
      (fun N : ℕ => ∑ m ∈ window N, w N m * t m)
      atTop (𝓝 (L * ∑' m : ℤ, t m)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hbound
  let F : ℕ → ℤ → ℂ :=
    fun N m => if m ∈ window N then w N m * t m else 0
  have hsum : Summable (fun m : ℤ => C * ‖t m‖) :=
    ht.norm.mul_left C
  have hpoint :
      ∀ m : ℤ, Tendsto (fun N : ℕ => F N m)
        atTop (𝓝 (L * t m)) := by
    intro m
    apply ((hw m).mul_const (t m)).congr'
    filter_upwards [q8409_window_eventually m] with N hN
    simp only [F, if_pos hN]
  have hdom :
      ∀ᶠ N : ℕ in atTop, ∀ m : ℤ, ‖F N m‖ ≤ C * ‖t m‖ := by
    apply Filter.Eventually.of_forall
    intro N m
    dsimp only [F]
    split_ifs with hm
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC N m) (norm_nonneg (t m))
    · simpa only [norm_zero] using mul_nonneg hC0 (norm_nonneg (t m))
  have hlim := tendsto_tsum_of_dominated_convergence hsum hpoint hdom
  have hfinite (N : ℕ) :
      (∑' m : ℤ, F N m) = ∑ m ∈ window N, w N m * t m := by
    calc
      (∑' m : ℤ, F N m) = ∑ m ∈ window N, F N m := by
        apply tsum_eq_sum
        intro m hm
        simp only [F, if_neg hm]
      _ = ∑ m ∈ window N, w N m * t m := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [F, if_pos hm]
  simpa only [hfinite, tsum_mul_left] using hlim

/-- SumSide decomposition in terms of bilateral sums. -/
lemma q8409_sumSide_eq (q ζ z : ℂ) :
    sumSide q ζ z =
      ((∑' m : ℤ, termA q ζ z m) + (∑' m : ℤ, termB q ζ z m)) +
        ratioInfinity q ζ * (∑' m : ℤ, termC q ζ z m) := by
  simp only [sumSide, termA, termB, termC, Sigma, tsum_mul_left]
  <;> ring

/-- The raw RHS limit with the common scalar factor S/S. -/
lemma q8409_RHS_limit_raw
    (q ζ z : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hpoles : ∀ m : ℤ,
      z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧
      z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
      (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m) +
      (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m))
      atTop
      (𝓝 ((infiniteSix q (paramsNum q ζ) /
              infiniteSix q (paramsNum q ζ)) *
            ((∑' m : ℤ, termA q ζ z m) +
             (∑' m : ℤ, termB q ζ z m)) +
          ratioInfinity q ζ * (∑' m : ℤ, termC q ζ z m))) := by
  let L : ℂ := infiniteSix q (paramsNum q ζ) /
    infiniteSix q (paramsNum q ζ)
  have hA := q8409_window_sum_tendsto
    (rhoA q ζ) (termA q ζ z) L
    (termA_summable q ζ z hq hq0 hzeta0 hz0 hpoles)
    (by
      simpa only [rhoA] using
        (q8406_rhoA_uniform_norm_bound q ζ hq))
    (q8405_rhoA_tendsto_self_div q ζ hq)
  have hB := q8409_window_sum_tendsto
    (rhoB q ζ) (termB q ζ z) L
    (termB_summable q ζ z hq hq0 hzeta0 hz0 hpoles)
    (by
      simpa only [rhoB] using
        (q8406_rhoB_uniform_norm_bound q ζ hq))
    (q8405_rhoB_tendsto_self_div q ζ hq)
  have hC := q8409_window_sum_tendsto
    (rhoC q ζ) (termC q ζ z) (ratioInfinity q ζ)
    (termC_summable q ζ z hq hq0 hzeta0 hz0 hpoles)
    (by
      simpa only [rhoC] using
        (q8406_rhoC_uniform_norm_bound q ζ hq))
    (rhoC_tendsto_ratioInfinity q ζ hq hq0 hzeta0)
  simpa only [L, mul_add] using (hA.add hB).add hC

/-- Nonvanishing of a q-Pochhammer pair from the avoidance hypothesis. -/
lemma q8409_pair_nonzero
    (q x : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hxq : ∀ m : ℤ, x ≠ q ^ m) :
    qPochhammerInfinity x q ≠ 0 ∧
      qPochhammerInfinity (q / x) q ≠ 0 := by
  constructor
  · apply qPochhammerInfinity_ne_zero x q hq
    intro n hn
    change 1 - x * q ^ n = 0 at hn
    have hmul : x * q ^ n = 1 := (sub_eq_zero.mp hn).symm
    apply hxq (-(n : ℤ))
    calc
      x = 1 / q ^ n := (eq_div_iff (pow_ne_zero n hq0)).2 hmul
      _ = q ^ (-(n : ℤ)) := by
        simp only [zpow_neg, zpow_natCast, one_div]
  · apply qPochhammerInfinity_ne_zero (q / x) q hq
    intro n hn
    change 1 - (q / x) * q ^ n = 0 at hn
    have hmul : (q / x) * q ^ n = 1 := (sub_eq_zero.mp hn).symm
    have hp : q ^ (n + 1) = x := by
      calc
        q ^ (n + 1) = ((q / x) * q ^ n) * x := by
          rw [pow_succ]
          field_simp [hx0] <;> ring
        _ = x := by rw [hmul, one_mul]
    apply hxq ((n + 1 : ℕ) : ℤ)
    simpa only [zpow_natCast] using hp.symm

/-- Nonvanishing of infiniteSix from avoidance hypotheses. -/
lemma q8409_num_nonzero_of_avoid
    (q ζ : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hzq : ∀ m : ℤ, ζ ≠ q ^ m)
    (hzq2 : ∀ m : ℤ, ζ ^ 2 ≠ q ^ m) :
    infiniteSix q (paramsNum q ζ) ≠ 0 := by
  obtain ⟨h1, h2⟩ := q8409_pair_nonzero q ζ hq hq0 hzeta0 hzq
  obtain ⟨h3, h4⟩ :=
    q8409_pair_nonzero q (ζ ^ 2) hq hq0 (pow_ne_zero 2 hzeta0) hzq2
  exact q8405_num_nonzero_of_four q ζ hq h1 h2 h3 h4

/-- Collision cancellation: A + B = 0 when ζ² = q^r. -/
lemma q8409_collision_cancel
    (q ζ z : ℂ) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0)
    (hzq : ∀ m : ℤ, ζ ≠ q ^ m)
    (r : ℤ) (hr : ζ ^ 2 = q ^ r) :
    (∑' m : ℤ, termA q ζ z m) +
      (∑' m : ℤ, termB q ζ z m) = 0 := by
  have htwo (m : ℤ) : (2 : ℤ) ∣ 3 * m * (m + 1) := by
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨3 * k * (m + 1), by rw [hk]; ring⟩
    · exact ⟨3 * m * (k + 1), by rw [hk]; ring⟩
  have hE (n s : ℤ) :
      3 * (n + s) * (n + s + 1) / 2 =
        3 * n * (n + 1) / 2 + 3 * s * n +
          3 * s * (s + 1) / 2 := by
    have hn := Int.ediv_mul_cancel (htwo n)
    have hs := Int.ediv_mul_cancel (htwo s)
    have hns := Int.ediv_mul_cancel (htwo (n + s))
    nlinarith
  have hphase :
      (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2) =
        -(ζ ^ (3 * (r + 1))) := by
    rcases Int.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hrEven : Even r := ⟨s, hs⟩
      have hrSign : (-1 : ℂ) ^ r = 1 := by
        simp [neg_one_zpow_eq_ite, hrEven]
      have hsquare : ζ ^ 2 = (q ^ s) ^ 2 := by
        calc
          ζ ^ 2 = q ^ r := hr
          _ = q ^ (s + s) := by rw [hs]
          _ = q ^ s * q ^ s := by rw [zpow_add₀ hq0]
          _ = (q ^ s) ^ 2 := by ring
      have hfactor : (ζ - q ^ s) * (ζ + q ^ s) = 0 := by
        calc
          (ζ - q ^ s) * (ζ + q ^ s) = ζ ^ 2 - (q ^ s) ^ 2 := by ring
          _ = 0 := by rw [hsquare]; ring
      have hroot : q ^ s = -ζ := by
        rcases mul_eq_zero.mp hfactor with hpos | hneg
        · exact (hzq s (sub_eq_zero.mp hpos)).elim
        · linear_combination hneg
      have hKnotEven : ¬ Even (3 * (r + 1)) := by
        rintro ⟨t, ht⟩
        rw [hs] at ht
        omega
      have hKsign : (-1 : ℂ) ^ (3 * (r + 1)) = -1 := by
        simp [neg_one_zpow_eq_ite, hKnotEven]
      have hEr : 3 * r * (r + 1) / 2 = s * (3 * (r + 1)) := by
        rw [hs]
        rw [show 3 * (s + s) * (s + s + 1) =
            (s * (3 * (s + s + 1))) * 2 by ring,
          Int.mul_ediv_cancel _ (by norm_num : (2 : ℤ) ≠ 0)]
      calc
        (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2)
            = q ^ (3 * r * (r + 1) / 2) := by rw [hrSign]; ring
        _ = q ^ (s * (3 * (r + 1))) := by rw [hEr]
        _ = (q ^ s) ^ (3 * (r + 1)) := by rw [zpow_mul]
        _ = (-ζ) ^ (3 * (r + 1)) := by rw [hroot]
        _ = -(ζ ^ (3 * (r + 1))) := by
          rw [show (-ζ : ℂ) = (-1 : ℂ) * ζ by ring,
            mul_zpow, hKsign]
          ring
    · have hrNotEven : ¬ Even r := by
        rintro ⟨t, ht⟩
        rw [hs] at ht
        omega
      have hrSign : (-1 : ℂ) ^ r = -1 := by
        simp [neg_one_zpow_eq_ite, hrNotEven]
      have hEr : 3 * r * (r + 1) / 2 = r * (3 * (s + 1)) := by
        rw [hs]
        rw [show 3 * (2 * s + 1) * (2 * s + 1 + 1) =
            ((2 * s + 1) * (3 * (s + 1))) * 2 by ring,
          Int.mul_ediv_cancel _ (by norm_num : (2 : ℤ) ≠ 0)]
      have hp : (ζ ^ (2 : ℕ)) ^ (3 * (s + 1)) =
          ζ ^ (3 * (r + 1)) := by
        calc
          (ζ ^ (2 : ℕ)) ^ (3 * (s + 1))
              = ζ ^ ((2 : ℤ) * (3 * (s + 1))) := by
                simpa using (zpow_mul ζ (2 : ℤ) (3 * (s + 1))).symm
          _ = ζ ^ (3 * (r + 1)) := by
            congr 1
            rw [hs]
            ring
      calc
        (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2)
            = -(q ^ (3 * r * (r + 1) / 2)) := by rw [hrSign]; ring
        _ = -(q ^ (r * (3 * (s + 1)))) := by rw [hEr]
        _ = -((q ^ r) ^ (3 * (s + 1))) := by rw [zpow_mul]
        _ = -((ζ ^ 2) ^ (3 * (s + 1))) := by rw [← hr]
        _ = -(ζ ^ (3 * (r + 1))) := by rw [hp]
  have hcross (n : ℤ) : q ^ (3 * r * n) = ζ ^ (6 * n) := by
    calc
      q ^ (3 * r * n) = q ^ (r * (3 * n)) := by congr 1; ring
      _ = (q ^ r) ^ (3 * n) := by rw [zpow_mul]
      _ = (ζ ^ 2) ^ (3 * n) := by rw [← hr]
      _ = ζ ^ ((2 : ℤ) * (3 * n)) := by
        simpa using (zpow_mul ζ (2 : ℤ) (3 * n)).symm
      _ = ζ ^ (6 * n) := by congr 1; ring
  have hzcombine (n : ℤ) :
      ζ ^ (-3 * (n + r)) * ζ ^ (6 * n) * ζ ^ (3 * (r + 1)) =
        ζ ^ (3 * n + 3) := by
    rw [← zpow_add₀ hzeta0, ← zpow_add₀ hzeta0]
    congr 1
    ring
  have hzright (n : ℤ) :
      ζ ^ (3 : ℕ) * (ζ ^ (3 : ℕ)) ^ n = ζ ^ (3 * n + 3) := by
    have hv : (ζ ^ (3 : ℕ)) ^ n = ζ ^ ((3 : ℤ) * n) := by
      simpa using (zpow_mul ζ (3 : ℤ) n).symm
    rw [hv, ← zpow_natCast ζ 3, ← zpow_add₀ hzeta0]
    congr 1
    ring
  have hden (n : ℤ) :
      1 - (z / ζ) * q ^ (n + r) = 1 - (z * ζ) * q ^ n := by
    rw [zpow_add₀ hq0, ← hr]
    field_simp [hzeta0] <;> ring
  have hnum (n : ℤ) :
      (-1 : ℂ) ^ (n + r) * (ζ ^ (-3 : ℤ)) ^ (n + r) *
          q ^ (3 * (n + r) * (n + r + 1) / 2) =
        -(ζ ^ (3 : ℕ) * ((-1 : ℂ) ^ n *
          (ζ ^ (3 : ℕ)) ^ n * q ^ (3 * n * (n + 1) / 2))) := by
    have hsignsplit : (-1 : ℂ) ^ (n + r) =
        (-1 : ℂ) ^ n * (-1 : ℂ) ^ r := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hzsplit : (ζ ^ (-3 : ℤ)) ^ (n + r) = ζ ^ (-3 * (n + r)) := by
      simpa using (zpow_mul ζ (-3 : ℤ) (n + r)).symm
    have hqsplit : q ^ (3 * (n + r) * (n + r + 1) / 2) =
        q ^ (3 * n * (n + 1) / 2) * q ^ (3 * r * n) *
          q ^ (3 * r * (r + 1) / 2) := by
      rw [hE n r, zpow_add₀ hq0, zpow_add₀ hq0]
    calc
      (-1 : ℂ) ^ (n + r) * (ζ ^ (-3 : ℤ)) ^ (n + r) *
          q ^ (3 * (n + r) * (n + r + 1) / 2)
          = (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) *
              (ζ ^ (-3 * (n + r)) * ζ ^ (6 * n)) *
              ((-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2)) := by
                rw [hsignsplit, hzsplit, hqsplit, hcross n]
                ring
      _ = -((-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) *
            (ζ ^ (-3 * (n + r)) * ζ ^ (6 * n) *
              ζ ^ (3 * (r + 1)))) := by
                rw [hphase]
                ring
      _ = -((-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) *
            ζ ^ (3 * n + 3)) := by rw [hzcombine n]
      _ = -(ζ ^ (3 : ℕ) * ((-1 : ℂ) ^ n *
            (ζ ^ (3 : ℕ)) ^ n * q ^ (3 * n * (n + 1) / 2))) := by
              rw [← hzright n]
              ring
  have hterm (n : ℤ) :
      termB q ζ z (n + r) = -termA q ζ z n := by
    dsimp only [termA, termB, SigmaTerm]
    rw [hden n, hnum n]
    ring
  have hreindex :
      (∑' n : ℤ, termB q ζ z n) =
        ∑' n : ℤ, termB q ζ z (n + r) := by
    simpa only [Equiv.coe_addRight] using
      ((Equiv.addRight r).tsum_eq (termB q ζ z)).symm
  rw [hreindex]
  simp_rw [hterm]
  rw [tsum_neg]
  ring

/-- The sum over window(N) converges to the sum side as N → ∞. -/
lemma RHS_limit (q ζ z : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hzq : ∀ m : ℤ, ζ ≠ q ^ m)
    (hpoles : ∀ m : ℤ,
      z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧
      z ≠ q ^ m ∧ z * ζ ≠ q ^ m) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
      (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m) +
      (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m))
      Filter.atTop (nhds (sumSide q ζ z)) := by
  have hraw := q8409_RHS_limit_raw q ζ z hq hq0 hzeta0 hz0 hpoles
  rw [q8409_sumSide_eq]
  by_cases hcollision : ∃ r : ℤ, ζ ^ 2 = q ^ r
  · obtain ⟨r, hr⟩ := hcollision
    have hcancel := q8409_collision_cancel q ζ z hq0 hzeta0 hzq r hr
    simpa only [hcancel, mul_zero, zero_add] using hraw
  · have hzq2 : ∀ r : ℤ, ζ ^ 2 ≠ q ^ r := by
      intro r hr
      exact hcollision ⟨r, hr⟩
    have hnum : infiniteSix q (paramsNum q ζ) ≠ 0 :=
      q8409_num_nonzero_of_avoid q ζ hq hq0 hzeta0 hzq hzq2
    simpa only [div_self hnum, one_mul] using hraw

/-- The Watson identity follows from FinitePF and the limit step. -/
theorem watson_from_FinitePF (q ζ z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : ζ ≠ 0) (hz0 : z ≠ 0)
    (hzq : ∀ m : ℤ, ζ ≠ q ^ m)
    (hpoles : ∀ m : ℤ, z ≠ ζ * q ^ m ∧ z ≠ q ^ m / ζ ∧ z ≠ q ^ m ∧ z * ζ ≠ q ^ m)
    (hFinitePF : FinitePF q ζ z) :
    sumSide q ζ z = productSide q ζ z := by
  -- For each N > 0, hFinitePF gives F_N = RHS_sum
  -- Take limits on both sides using F_N_limit and RHS_limit
  have hF_N_lim := F_N_limit q ζ z hq hq0 hzeta0 hz0 hpoles
  have hRHS_lim := RHS_limit q ζ z hq hq0 hzeta0 hz0 hzq hpoles
  -- F_N → productSide and RHS_sum → sumSide
  -- By FinitePF, F_N = RHS_sum for all N > 0
  -- So the limits must be equal
  have h1 : Tendsto (fun N : ℕ => F_N ζ q z N) atTop (𝓝 (productSide q ζ z)) := hF_N_lim
  have h2 : Tendsto (fun N : ℕ => (∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
      (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m) +
      (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m)) atTop (𝓝 (sumSide q ζ z)) := hRHS_lim
  -- For N > 0, F_N = RHS_sum by hFinitePF
  have h3 : ∀ N : ℕ, 0 < N → F_N ζ q z N =
      (∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
      (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m) +
      (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m) := by
    intro N hN
    exact hFinitePF N hN
  -- The two sequences are eventually equal, so their limits are equal
  have h4 : Tendsto (fun N : ℕ => F_N ζ q z N) atTop (𝓝 (sumSide q ζ z)) := by
    -- For N ≥ 1, the two sequences are equal
    have h5 : (fun N : ℕ =>
        (∑ m ∈ window N, rhoA q ζ N m * termA q ζ z m) +
        (∑ m ∈ window N, rhoB q ζ N m * termB q ζ z m) +
        (∑ m ∈ window N, rhoC q ζ N m * termC q ζ z m)) =ᶠ[atTop]
        (fun N : ℕ => F_N ζ q z N) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      rw [h3 N (by omega)]
    exact h2.congr' h5
  -- By uniqueness of limits, productSide = sumSide
  have h5 : productSide q ζ z = sumSide q ζ z :=
    tendsto_nhds_unique h1 h4
  exact h5.symm

end Q8367

/-! ## The Watson three-term identity (2.3.1) -/

/-- Watson's three-term identity (Andrews-Berndt Lemma 2.3.2, eq. 2.3.1).

For |q| < 1, q ≠ 0, zeta ≠ 0, z ≠ 0, zeta avoiding q^m, and z avoiding poles:
  zeta^3 * Sigma(z*zeta, zeta^3, q) + Sigma(z/zeta, zeta^(-3), q)
  - zeta * (zeta^2, q/zeta^2; q)_inf / (zeta, q/zeta; q)_inf * Sigma(z, 1, q)
  = (zeta, q/zeta, zeta^2, q/zeta^2, q, q; q)_inf / (z/zeta, q*zeta/z, z, q/z, z*zeta, q/(z*zeta); q)_inf

Pole avoidance:
  - zeta ≠ q^m for all m ∈ ℤ (ensures denominator (zeta; q)_inf * (q/zeta; q)_inf ≠ 0)
  - z ≠ zeta*q^m, z ≠ q^m/zeta, z ≠ q^m, z*zeta ≠ q^m for all m ∈ ℤ

Numerically verified in scripts/verify_watson_corrected.py at 2 generic complex points
(z = 1.7, zeta = 1.3 and z = 1.8+0.7i, zeta = 1.2+0.3i), rel_err < 1e-14.
MASTER verified at 2 generic points with rel_err ≈ 1e-29.

This is the master identity from which the specializations W1 and W2 are derived.
The specializations use Q = q^25, z = q^10, zeta = q^5 (W1) and z = q^5, zeta = q^10 (W2),
which satisfy zeta ≠ Q^m since q^5 ≠ (q^25)^m = q^{25m} for any m ∈ ℤ.
-/
theorem watson_three_term (q zeta z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hzeta0 : zeta ≠ 0) (hz0 : z ≠ 0)
    (hzq : ∀ m : ℤ, zeta ≠ q ^ m)
    (hpoles : ∀ m : ℤ, z ≠ zeta * q ^ m ∧ z ≠ q ^ m / zeta ∧ z ≠ q ^ m ∧ z * zeta ≠ q ^ m) :
    zeta ^ 3 * Sigma (z * zeta) (zeta ^ 3) q +
    Sigma (z / zeta) (zeta ^ (-3 : ℤ)) q -
    zeta * (qPochhammerInfinity (zeta ^ 2) q * qPochhammerInfinity (q / (zeta ^ 2)) q) /
        (qPochhammerInfinity zeta q * qPochhammerInfinity (q / zeta) q) * Sigma z 1 q =
      (qPochhammerInfinity zeta q * qPochhammerInfinity (q / zeta) q *
       qPochhammerInfinity (zeta ^ 2) q * qPochhammerInfinity (q / (zeta ^ 2)) q *
       qPochhammerInfinity q q * qPochhammerInfinity q q) /
      (qPochhammerInfinity (z / zeta) q * qPochhammerInfinity (q * zeta / z) q *
       qPochhammerInfinity z q * qPochhammerInfinity (q / z) q *
       qPochhammerInfinity (z * zeta) q * qPochhammerInfinity (q / (z * zeta)) q) := by
  -- Split into collision and generic cases
  by_cases hcollision : ∃ r : ℤ, zeta ^ 2 = q ^ r
  · -- Collision case: zeta^2 = q^r for some r
      -- In this case, the coefficient of Sigma(z,1,q) vanishes
      -- and both sides reduce to a bilateral cancellation
      rcases hcollision with ⟨r, hr⟩

      have two_dvd_sigma (m : ℤ) :
          (2 : ℤ) ∣ 3 * m * (m + 1) := by
        rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨3 * k * (m + 1), by rw [hk]; ring⟩
        · exact ⟨3 * m * (k + 1), by rw [hk]; ring⟩

      have sigma_exp_add (n s : ℤ) :
          3 * (n + s) * (n + s + 1) / 2 =
            3 * n * (n + 1) / 2 + 3 * s * n +
              3 * s * (s + 1) / 2 := by
        have hX :
            3 * (n + s) * (n + s + 1) =
              3 * n * (n + 1) + (3 * s * n) * 2 +
                3 * s * (s + 1) := by
          ring
        rw [hX,
          half_split _ _ _ (two_dvd_sigma n) (two_dvd_sigma s)]

      -- Core phase identity:
      -- (-1)^r q^(3r(r+1)/2) = - zeta^(3(r+1)).
      --
      -- If r is odd this follows directly from zeta^2=q^r.
      -- If r=2s, hzq s rules out zeta=q^s, so zeta=-q^s.
      have hphase :
          (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2) =
            -(zeta ^ (3 * (r + 1))) := by
        rcases Int.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
        · -- r is even, r = 2s
          have hrEven : Even r := ⟨s, hs⟩
          have hrSign : (-1 : ℂ) ^ r = 1 := by
            simp [neg_one_zpow_eq_ite, hrEven]

          have hsquare : zeta ^ 2 = (q ^ s) ^ 2 := by
            calc
              zeta ^ 2 = q ^ r := hr
              _ = q ^ (s + s) := by rw [hs]
              _ = q ^ s * q ^ s := by rw [zpow_add₀ hq0]
              _ = (q ^ s) ^ 2 := by ring

          have hfactor :
              (zeta - q ^ s) * (zeta + q ^ s) = 0 := by
            calc
              (zeta - q ^ s) * (zeta + q ^ s)
                  = zeta ^ 2 - (q ^ s) ^ 2 := by ring
              _ = 0 := by rw [hsquare]; ring

          have hroot : q ^ s = -zeta := by
            rcases mul_eq_zero.mp hfactor with hpos | hneg
            · exfalso
              apply hzq s
              exact sub_eq_zero.mp hpos
            · linear_combination hneg

          have hKnotEven : ¬ Even (3 * (r + 1)) := by
            rintro ⟨t, ht⟩
            rw [hs] at ht
            omega

          have hKsign :
              (-1 : ℂ) ^ (3 * (r + 1)) = -1 := by
            simp [neg_one_zpow_eq_ite, hKnotEven]

          have hEr :
              3 * r * (r + 1) / 2 =
                s * (3 * (r + 1)) := by
            rw [hs]
            rw [show
                3 * (s + s) * (s + s + 1) =
                  (s * (3 * (s + s + 1))) * 2 by ring,
              Int.mul_ediv_cancel _ (by norm_num : (2 : ℤ) ≠ 0)]

          calc
            (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2)
                = q ^ (3 * r * (r + 1) / 2) := by
                    rw [hrSign]
                    ring
            _ = q ^ (s * (3 * (r + 1))) := by rw [hEr]
            _ = (q ^ s) ^ (3 * (r + 1)) := by rw [zpow_mul]
            _ = (-zeta) ^ (3 * (r + 1)) := by rw [hroot]
            _ = -(zeta ^ (3 * (r + 1))) := by
                  rw [show (-zeta : ℂ) = (-1 : ℂ) * zeta by ring,
                    mul_zpow, hKsign]
                  ring

        · -- r is odd, r = 2s + 1
          have hrNotEven : ¬ Even r := by
            rintro ⟨t, ht⟩
            rw [hs] at ht
            omega
          have hrSign : (-1 : ℂ) ^ r = -1 := by
            simp [neg_one_zpow_eq_ite, hrNotEven]

          have hEr :
              3 * r * (r + 1) / 2 =
                r * (3 * (s + 1)) := by
            rw [hs]
            -- 3 * (2s+1) * (2s+2) / 2 = 3 * (2s+1) * (s+1) = r * 3 * (s+1)
            -- Use the fact that (2s+2) = 2*(s+1)
            have h1 : (2 * s + 1 + 1 : ℤ) = 2 * (s + 1) := by ring
            rw [h1]
            -- Now we have 3 * (2s+1) * (2*(s+1)) / 2
            -- First rewrite to remove the parentheses: 3 * (2s+1) * 2 * (s+1) / 2
            have h2 : 3 * (2 * s + 1) * (2 * (s + 1)) = 3 * (2 * s + 1) * 2 * (s + 1) := by ring
            rw [h2]
            -- Use Int.div_add_mod and show the remainder is 0
            have h3 : 3 * (2 * s + 1) * 2 * (s + 1) % 2 = 0 := by
              rw [Int.emod_eq_zero_of_dvd]
              use 3 * (2 * s + 1) * (s + 1)
              ring
            have h4 : 3 * (2 * s + 1) * 2 * (s + 1) / 2 = 3 * (2 * s + 1) * (s + 1) := by
              have h5 : 3 * (2 * s + 1) * 2 * (s + 1) = 2 * (3 * (2 * s + 1) * (s + 1)) := by ring
              rw [h5]
              rw [Int.mul_ediv_cancel_left _ (by norm_num)]
            rw [h4]
            ring_nf

          have hp :
              (zeta ^ (2 : ℕ)) ^ (3 * (s + 1)) =
                zeta ^ (3 * (r + 1)) := by
            calc
              (zeta ^ (2 : ℕ)) ^ (3 * (s + 1))
                  = zeta ^ ((2 : ℤ) * (3 * (s + 1))) := by
                      simpa using
                        (zpow_mul zeta (2 : ℤ) (3 * (s + 1))).symm
              _ = zeta ^ (3 * (r + 1)) := by
                    congr 1
                    rw [hs]
                    ring

          calc
            (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2)
                = -(q ^ (3 * r * (r + 1) / 2)) := by
                    rw [hrSign]
                    ring
            _ = -(q ^ (r * (3 * (s + 1)))) := by rw [hEr]
            _ = -((q ^ r) ^ (3 * (s + 1))) := by rw [zpow_mul]
            _ = -((zeta ^ 2) ^ (3 * (s + 1))) := by rw [← hr]
            _ = -(zeta ^ (3 * (r + 1))) := by rw [hp]

      have hcross (n : ℤ) :
          q ^ (3 * r * n) = zeta ^ (6 * n) := by
        calc
          q ^ (3 * r * n) = q ^ (r * (3 * n)) := by
            congr 1
            ring
          _ = (q ^ r) ^ (3 * n) := by rw [zpow_mul]
          _ = (zeta ^ 2) ^ (3 * n) := by rw [← hr]
          _ = zeta ^ ((2 : ℤ) * (3 * n)) := by
            simpa using (zpow_mul zeta (2 : ℤ) (3 * n)).symm
          _ = zeta ^ (6 * n) := by
            congr 1
            ring

      have hzcombine (n : ℤ) :
          zeta ^ (-3 * (n + r)) *
              zeta ^ (6 * n) *
              zeta ^ (3 * (r + 1)) =
            zeta ^ (3 * n + 3) := by
        rw [← zpow_add₀ hzeta0, ← zpow_add₀ hzeta0]
        congr 1
        ring

      have hzright (n : ℤ) :
          zeta ^ (3 : ℕ) * (zeta ^ (3 : ℕ)) ^ n =
            zeta ^ (3 * n + 3) := by
        have hv :
            (zeta ^ (3 : ℕ)) ^ n = zeta ^ ((3 : ℤ) * n) := by
          simpa using (zpow_mul zeta (3 : ℤ) n).symm
        rw [hv, ← zpow_natCast zeta 3, ← zpow_add₀ hzeta0]
        congr 1
        ring

      have hden (n : ℤ) :
          1 - (z / zeta) * q ^ (n + r) =
            1 - (z * zeta) * q ^ n := by
        rw [zpow_add₀ hq0]
        have h1 : (z / zeta) * (q ^ n * q ^ r) = (z / zeta) * (q ^ n * zeta ^ 2) := by rw [hr]
        rw [h1]
        field_simp [hzeta0]
        <;> ring

      have hnum (n : ℤ) :
          (-1 : ℂ) ^ (n + r) *
              (zeta ^ (-3 : ℤ)) ^ (n + r) *
              q ^ (3 * (n + r) * (n + r + 1) / 2) =
            -(zeta ^ (3 : ℕ) *
              ((-1 : ℂ) ^ n *
                (zeta ^ (3 : ℕ)) ^ n *
                q ^ (3 * n * (n + 1) / 2))) := by
        have hsignsplit :
            (-1 : ℂ) ^ (n + r) =
              (-1 : ℂ) ^ n * (-1 : ℂ) ^ r := by
          rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

        have hzsplit :
            (zeta ^ (-3 : ℤ)) ^ (n + r) =
              zeta ^ (-3 * (n + r)) := by
          simpa using
            (zpow_mul zeta (-3 : ℤ) (n + r)).symm

        have hqsplit :
            q ^ (3 * (n + r) * (n + r + 1) / 2) =
              q ^ (3 * n * (n + 1) / 2) *
                q ^ (3 * r * n) *
                q ^ (3 * r * (r + 1) / 2) := by
          rw [sigma_exp_add n r, zpow_add₀ hq0, zpow_add₀ hq0]

        calc
          (-1 : ℂ) ^ (n + r) *
              (zeta ^ (-3 : ℤ)) ^ (n + r) *
              q ^ (3 * (n + r) * (n + r + 1) / 2)
              =
              ((-1 : ℂ) ^ n * (-1 : ℂ) ^ r) *
                zeta ^ (-3 * (n + r)) *
                (q ^ (3 * n * (n + 1) / 2) *
                  q ^ (3 * r * n) *
                  q ^ (3 * r * (r + 1) / 2)) := by
                    rw [hsignsplit, hzsplit, hqsplit]
          _ =
              (-1 : ℂ) ^ n *
                q ^ (3 * n * (n + 1) / 2) *
                (zeta ^ (-3 * (n + r)) * zeta ^ (6 * n)) *
                ((-1 : ℂ) ^ r *
                  q ^ (3 * r * (r + 1) / 2)) := by
                    rw [hcross n]
                    ring
          _ =
              (-1 : ℂ) ^ n *
                q ^ (3 * n * (n + 1) / 2) *
                (zeta ^ (-3 * (n + r)) * zeta ^ (6 * n)) *
                (-(zeta ^ (3 * (r + 1)))) := by
                    rw [hphase]
          _ =
              -((-1 : ℂ) ^ n *
                q ^ (3 * n * (n + 1) / 2) *
                (zeta ^ (-3 * (n + r)) *
                  zeta ^ (6 * n) *
                  zeta ^ (3 * (r + 1)))) := by
                    ring
          _ =
              -((-1 : ℂ) ^ n *
                q ^ (3 * n * (n + 1) / 2) *
                zeta ^ (3 * n + 3)) := by
                    rw [hzcombine n]
          _ =
              -(zeta ^ (3 : ℕ) *
                ((-1 : ℂ) ^ n *
                  (zeta ^ (3 : ℕ)) ^ n *
                  q ^ (3 * n * (n + 1) / 2))) := by
                    rw [← hzright n]
                    ring

      have hterm (n : ℤ) :
          SigmaTerm (z / zeta) (zeta ^ (-3 : ℤ)) q (n + r) =
            -(zeta ^ (3 : ℕ) *
              SigmaTerm (z * zeta) (zeta ^ (3 : ℕ)) q n) := by
        unfold SigmaTerm
        rw [hden n, hnum n]
        ring

      have hreindex :
          Sigma (z / zeta) (zeta ^ (-3 : ℤ)) q =
            ∑' n : ℤ,
              SigmaTerm (z / zeta) (zeta ^ (-3 : ℤ)) q (n + r) := by
        unfold Sigma
        calc
          (∑' n : ℤ,
              SigmaTerm (z / zeta) (zeta ^ (-3 : ℤ)) q n)
              =
              ∑' n : ℤ,
                SigmaTerm (z / zeta) (zeta ^ (-3 : ℤ)) q
                  ((Equiv.addRight r) n) :=
            ((Equiv.addRight r).tsum_eq
              (fun m : ℤ =>
                SigmaTerm (z / zeta) (zeta ^ (-3 : ℤ)) q m)).symm
          _ =
              ∑' n : ℤ,
                SigmaTerm (z / zeta) (zeta ^ (-3 : ℤ)) q (n + r) := by
            apply tsum_congr
            intro n
            simp only [Equiv.coe_addRight]

      have hcancel :
          zeta ^ (3 : ℕ) *
              Sigma (z * zeta) (zeta ^ (3 : ℕ)) q +
            Sigma (z / zeta) (zeta ^ (-3 : ℤ)) q = 0 := by
        rw [hreindex]
        unfold Sigma
        rw [← tsum_mul_left]
        rw [show
            (∑' n : ℤ,
              SigmaTerm (z / zeta) (zeta ^ (-3 : ℤ)) q (n + r)) =
              ∑' n : ℤ,
                -(zeta ^ (3 : ℕ) *
                  SigmaTerm (z * zeta) (zeta ^ (3 : ℕ)) q n) by
            exact tsum_congr hterm]
        rw [tsum_neg]
        ring

      have product_zero_of_factor (x : ℂ) (k : ℕ)
          (hk : 1 - x * q ^ k = 0) :
          qPochhammerInfinity x q = 0 := by
        rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift
            x q hq (k + 1),
          Upstream.finiteQPoch_succ, hk]
        ring

      by_cases hrle : r ≤ 0
      · -- r ≤ 0: (zeta^2;q)_∞ has the zero factor k=-r.
        let k : ℕ := (-r).toNat
        have hk0 : 0 ≤ -r := by omega
        have hk : (k : ℤ) = -r := by
          dsimp [k]
          exact Int.toNat_of_nonneg hk0
        have hqk : (q ^ k : ℂ) = q ^ (-r) := by
          rw [← zpow_natCast q k, hk]
        have hfactor :
            1 - zeta ^ 2 * q ^ k = 0 := by
          rw [hqk, hr, ← zpow_add₀ hq0]
          simp
        have hPzero :
            qPochhammerInfinity (zeta ^ 2) q = 0 :=
          product_zero_of_factor (zeta ^ 2) k hfactor
        simpa [hPzero] using hcancel

      · -- r ≥ 1: (q/zeta^2;q)_∞ has the zero factor k=r-1.
        have hr1 : 1 ≤ r := by omega
        let k : ℕ := (r - 1).toNat
        have hk0 : 0 ≤ r - 1 := by omega
        have hk : (k : ℤ) = r - 1 := by
          dsimp [k]
          exact Int.toNat_of_nonneg hk0
        have hqk : (q ^ k : ℂ) = q ^ (r - 1) := by
          rw [← zpow_natCast q k, hk]
        have hdiv :
            q / q ^ r = q ^ (1 - r) := by
          rw [zpow_sub₀ hq0]
          simp
        have hfactor :
            1 - (q / (zeta ^ 2)) * q ^ k = 0 := by
          rw [hqk, hr, hdiv, ← zpow_add₀ hq0]
          have hexp : (1 - r) + (r - 1) = 0 := by ring
          rw [hexp]
          simp
        have hPzero :
            qPochhammerInfinity (q / (zeta ^ 2)) q = 0 :=
          product_zero_of_factor (q / (zeta ^ 2)) k hfactor
        simpa [hPzero] using hcancel
  · -- Generic case: zeta^2 ≠ q^r for all r
      -- The three pole families are distinct
      -- Use finite partial fraction decomposition of F_N(z)

      -- Derive hzq2 : ∀r, zeta^2 ≠ q^r from the no-collision hypothesis
      have hzq2 : ∀ r : ℤ, zeta ^ 2 ≠ q ^ r := by
        intro r hr
        exact hcollision ⟨r, hr⟩

      -- Derive hnum : infiniteSix q (paramsNum q zeta) ≠ 0
      -- This requires hzq and hzq2
      have hnum : Q8367.infiniteSix q (Q8367.paramsNum q zeta) ≠ 0 :=
        Q8367.q8409_num_nonzero_of_avoid q zeta hq hq0 hzeta0 hzq hzq2

      -- The Watson identity follows from FinitePF and the limit step.
      -- FinitePF: F_N = sum of partial fractions (finite algebra)
      -- Limit step: F_N → productSide, RHS_sum → sumSide as N → ∞
      --
      -- Numerically verified TRUE for 3 random (q,ζ,z) with N=2..6, rel_err < 1e-15.
      --
      -- The proof of FinitePF requires:
      -- 1. F_N_as_rational_function: express F_N as P(z)/Q(z) with explicit polynomials
      -- 2. normalized_partial_fractions_to_watson_poles: apply Lagrange interpolation
      -- 3. rhoA/B/C_eq_lagrangeCoeffA/B/C: identify residues with rhoA/B/C * termA/B/C
      -- 4. sigmaTerm_shift_identity: convert integer shifts to SigmaTerm expressions
      --
      -- See chatgpt-answers/Q8389-daf9b0d4.md for the detailed proof architecture.
      -- See scripts/verify_finitepf.py for numerical verification.
      --
      -- Once FinitePF is proved, watson_from_FinitePF gives the result directly.
      have hFinitePF : Q8367.FinitePF q zeta z := by
        intro N hN
        exact Q8367.FinitePF_proof_skeleton q zeta z N hN hq hq0 hzeta0 hz0 hzq hzq2 hpoles
      have h := Q8367.watson_from_FinitePF q zeta z hq hq0 hzeta0 hz0 hzq hpoles hFinitePF
      -- Convert sumSide = productSide to the explicit form
      simp [Q8367.sumSide, Q8367.productSide, Q8367.ratioInfinity] at h ⊢
      -- The expressions differ only in division associativity
      -- Use field_simp to normalize
      have h_div :
          zeta * (qPochhammerInfinity (zeta ^ 2) q * qPochhammerInfinity (q / zeta ^ 2) q) /
              (qPochhammerInfinity zeta q * qPochhammerInfinity (q / zeta) q) *
            Sigma z 1 q =
          zeta *
              (qPochhammerInfinity (zeta ^ 2) q * qPochhammerInfinity (q / zeta ^ 2) q /
                (qPochhammerInfinity zeta q * qPochhammerInfinity (q / zeta) q)) *
            Sigma z 1 q := by
        field_simp [hzeta0, hq0]
        <;> ring
      rw [h_div] at *
      -- The left side of h is sumSide which equals the LHS of watson_three_term
      -- The right side of h is productSide which equals the RHS of watson_three_term
      exact h

end RNotes.PartIII.Chapter02.Entry_2_1_2.WatsonFor1237

/-!
# Part I, Entry 12.3.7 (lost notebook p. 39)

Printed page 270, one-based PDF page 273, display (12.3.15).

Verbatim: *For `a ≠ 0`,*
```text
 1 - a ∑_{n=0}^{∞} q^{6n^2+6n+1} / ((-aq;q^6)_{n+1} (-q^5/a;q^6)_{n+1})
   - (1/a) ∑_{n=0}^{∞} q^{6n^2+6n+1} / ((-q/a;q^6)_{n+1} (-aq^5;q^6)_{n+1})
   - ∑_{n=0}^{∞} q^{6n^2+6n+2} / ((-aq^3;q^6)_{n+1} (-q^3/a;q^6)_{n+1})
   = (q^2;q^2)_∞^2 / ((q^6;q^6)_∞ (-aq;q^2)_∞ (-q/a;q^2)_∞).
```
Implicit hypotheses made explicit: `|q| < 1`, `q ≠ 0`, `a ≠ 0`, and
`-a ∉ {q^{2k+1} : k ∈ ℤ}` (exactly: no denominator vanishes).

Numerical check (mpmath, 40 digits, 3 complex points): residuals `< 3e-41`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_7

open RNotes RNotes.PartI.Chapter12.PF
open Filter
open scoped Topology

/-- Domain of (12.3.15). -/
def Domain (q a : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ (2 * k + 1))

/-! ## The auxiliary identity (12.3.13) used in the book's proof

Printed p. 269--270: for every `N ≥ 0` the finite identity (12.3.14) holds, and
letting `N → ∞` gives (12.3.13).  Both are PROVED below (no `sorry`). -/

theorem finite_12_3_14 (q a : ℂ) (ha : a ≠ 0)
    (hA : ∀ n : ℕ, 1 + a * q * (q ^ 6) ^ n ≠ 0)
    (hB : ∀ n : ℕ, 1 + q ^ 5 / a * (q ^ 6) ^ n ≠ 0) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), q ^ (6 * n ^ 2) /
        (poch (-(a * q)) (q ^ 6) (n + 1) * poch (-(q ^ 5 / a)) (q ^ 6) n)) - 1 +
      a * q * (∑ n ∈ Finset.range (N + 1), q ^ (6 * n ^ 2 + 6 * n) /
        (poch (-(a * q)) (q ^ 6) (n + 1) * poch (-(q ^ 5 / a)) (q ^ 6) (n + 1))) =
      -(q ^ (6 * (N + 1) ^ 2) /
        (poch (-(a * q)) (q ^ 6) (N + 1) * poch (-(q ^ 5 / a)) (q ^ 6) (N + 1))) := by
  have hAp : ∀ n, poch (-(a * q)) (q ^ 6) n ≠ 0 := by
    intro n; induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [poch, Upstream.finiteQPoch_succ]
      exact mul_ne_zero ih (by simpa [sub_eq_add_neg] using hA n)
  have hBp : ∀ n, poch (-(q ^ 5 / a)) (q ^ 6) n ≠ 0 := by
    intro n; induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [poch, Upstream.finiteQPoch_succ]
      exact mul_ne_zero ih (by simpa [sub_eq_add_neg] using hB n)
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, poch, Upstream.finiteQPoch_succ,
      Upstream.finiteQPoch_zero]
    have h0 := hA 0
    have h1 := hB 0
    simp only [pow_zero, mul_one] at h0 h1 ⊢
    have hq6 : q ^ (6 * 1 ^ 2) = (a * q) * (q ^ 5 / a) := by field_simp; ring
    have hq0' : q ^ (6 * 0 ^ 2 + 6 * 0) = 1 := by simp
    rw [hq6, hq0']
    simp only [sub_neg_eq_add, one_mul]
    generalize a * q = u at *
    generalize q ^ 5 / a = v at *
    field_simp
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1)]
    have hre : ∀ S t S' t' : ℂ, S + t - 1 + a * q * (S' + t') =
        (S - 1 + a * q * S') + t + a * q * t' := by intros; ring
    rw [hre, ih]
    have hPs : poch (-(a * q)) (q ^ 6) (N + 1 + 1) =
        poch (-(a * q)) (q ^ 6) (N + 1) * (1 + a * q * (q ^ 6) ^ (N + 1)) := by
      rw [poch, Upstream.finiteQPoch_succ]; ring
    have hQs : poch (-(q ^ 5 / a)) (q ^ 6) (N + 1 + 1) =
        poch (-(q ^ 5 / a)) (q ^ 6) (N + 1) * (1 + q ^ 5 / a * (q ^ 6) ^ (N + 1)) := by
      rw [poch, Upstream.finiteQPoch_succ]; ring
    have he1 : q ^ (6 * (N + 1) ^ 2 + 6 * (N + 1)) =
        q ^ (6 * (N + 1) ^ 2) * (q ^ 6) ^ (N + 1) := by
      rw [← pow_mul, ← pow_add]
    have he2 : q ^ (6 * (N + 1 + 1) ^ 2) =
        q ^ (6 * (N + 1) ^ 2) * ((q ^ 6) ^ (N + 1)) ^ 2 * q ^ 6 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [hPs, hQs, he1, he2]
    have hP := hAp (N + 1)
    have hQ := hBp (N + 1)
    have hA1 := hA (N + 1)
    have hB1 := hB (N + 1)
    generalize q ^ (6 * (N + 1) ^ 2) = T at *
    generalize (q ^ 6) ^ (N + 1) = X at *
    generalize poch (-(a * q)) (q ^ 6) (N + 1) = P at *
    generalize poch (-(q ^ 5 / a)) (q ^ 6) (N + 1) = Q at *
    have hq6 : q ^ 6 = (a * q) * (q ^ 5 / a) := by field_simp
    rw [hq6]
    generalize a * q = u at *
    generalize q ^ 5 / a = v at *
    have hB1' : 1 + X * v ≠ 0 := by rwa [mul_comm]
    have hA1' : 1 + X * u ≠ 0 := by rwa [mul_comm]
    field_simp
    ring


theorem aux_12_3_13 (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (hA : ∀ n : ℕ, 1 + a * q * (q ^ 6) ^ n ≠ 0)
    (hB : ∀ n : ℕ, 1 + q ^ 5 / a * (q ^ 6) ^ n ≠ 0) :
    1 - a * (∑' n : ℕ, q ^ (6 * n ^ 2 + 6 * n + 1) /
        (poch (-(a * q)) (q ^ 6) (n + 1) * poch (-(q ^ 5 / a)) (q ^ 6) (n + 1))) =
      ∑' n : ℕ, q ^ (6 * n ^ 2) /
        (poch (-(a * q)) (q ^ 6) (n + 1) * poch (-(q ^ 5 / a)) (q ^ 6) n) := by
  have hQ : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  set A : ℕ → ℂ := fun n => poch (-(a * q)) (q ^ 6) n with hAdef
  set B : ℕ → ℂ := fun n => poch (-(q ^ 5 / a)) (q ^ 6) n with hBdef
  have hPA := pinf_ne_zero_of _ _ hQ hA
  have hPB := pinf_ne_zero_of _ _ hQ hB
  have tA : Tendsto (fun n => A (n + 1)) atTop (𝓝 (pinf (-(a * q)) (q ^ 6))) :=
    (tendsto_finiteQPoch_atTop _ _ hQ).comp (tendsto_add_atTop_nat 1)
  have tB : Tendsto B atTop (𝓝 (pinf (-(q ^ 5 / a)) (q ^ 6))) :=
    tendsto_finiteQPoch_atTop _ _ hQ
  have tB1 : Tendsto (fun n => B (n + 1)) atTop (𝓝 (pinf (-(q ^ 5 / a)) (q ^ 6))) :=
    tB.comp (tendsto_add_atTop_nat 1)
  have t1 := (tA.mul tB).inv₀ (mul_ne_zero hPA hPB)
  have t2 := (tA.mul tB1).inv₀ (mul_ne_zero hPA hPB)
  have hf : Summable (fun n : ℕ => q ^ (6 * n ^ 2) / (A (n + 1) * B n)) := by
    simpa [div_eq_mul_inv] using
      summable_pow_mul_of_tendsto hq (k := fun n => 6 * n ^ 2)
        (fun n => by nlinarith) t1
  have hg : Summable (fun n : ℕ => q ^ (6 * n ^ 2 + 6 * n) / (A (n + 1) * B (n + 1))) := by
    simpa [div_eq_mul_inv] using
      summable_pow_mul_of_tendsto hq (k := fun n => 6 * n ^ 2 + 6 * n)
        (fun n => by nlinarith) t2
  have hR : Tendsto (fun N : ℕ => q ^ (6 * (N + 1) ^ 2) / (A (N + 1) * B (N + 1)))
      atTop (𝓝 0) := by
    have hs : Summable (fun N : ℕ => q ^ (6 * (N + 1) ^ 2) / (A (N + 1) * B (N + 1))) := by
      simpa [div_eq_mul_inv] using
        summable_pow_mul_of_tendsto hq (k := fun n => 6 * (n + 1) ^ 2)
          (fun n => by nlinarith) t2
    exact hs.tendsto_atTop_zero
  have hL : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range (N + 1), q ^ (6 * n ^ 2) / (A (n + 1) * B n)) - 1 +
        a * q * (∑ n ∈ Finset.range (N + 1),
          q ^ (6 * n ^ 2 + 6 * n) / (A (n + 1) * B (n + 1))))
      atTop (𝓝 ((∑' n : ℕ, q ^ (6 * n ^ 2) / (A (n + 1) * B n)) - 1 +
        a * q * ∑' n : ℕ, q ^ (6 * n ^ 2 + 6 * n) / (A (n + 1) * B (n + 1)))) := by
    have e1 := hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have e2 := hg.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact (e1.sub_const 1).add (e2.const_mul (a * q))
  have hL' : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range (N + 1), q ^ (6 * n ^ 2) / (A (n + 1) * B n)) - 1 +
        a * q * (∑ n ∈ Finset.range (N + 1),
          q ^ (6 * n ^ 2 + 6 * n) / (A (n + 1) * B (n + 1)))) atTop (𝓝 0) := by
    have := hR.neg
    rw [neg_zero] at this
    refine this.congr (fun N => ?_)
    exact (finite_12_3_14 q a ha hA hB N).symm
  have hEq := tendsto_nhds_unique hL hL'
  have hterm : (fun n : ℕ => q ^ (6 * n ^ 2 + 6 * n + 1) / (A (n + 1) * B (n + 1))) =
      fun n => q * (q ^ (6 * n ^ 2 + 6 * n) / (A (n + 1) * B (n + 1))) := by
    funext n; rw [pow_succ]; ring
  change 1 - a * (∑' n : ℕ, q ^ (6 * n ^ 2 + 6 * n + 1) / (A (n + 1) * B (n + 1))) =
    ∑' n : ℕ, q ^ (6 * n ^ 2) / (A (n + 1) * B n)
  rw [hterm, tsum_mul_left]
  linear_combination -hEq

theorem factorA_ne_zero (q a : ℂ) (hq0 : q ≠ 0) (horb : ∀ k : ℤ, a ≠ -(q ^ (2 * k + 1))) (n : ℕ) :
    1 + a * q * (q ^ 6) ^ n ≠ 0 := by
  intro h0
  apply horb (-(3 * (n : ℤ) + 1))
  have he : 2 * (-(3 * (n : ℤ) + 1)) + 1 = -((6 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hqn : q ^ (6 * n + 1) ≠ 0 := pow_ne_zero _ hq0
  rw [he, zpow_neg, zpow_natCast]
  have h1 : a * q ^ (6 * n + 1) = -1 := by
    rw [show q ^ (6 * n + 1) = q * (q ^ 6) ^ n by ring]; linear_combination h0
  field_simp
  linear_combination h1

theorem factorB_ne_zero (q a : ℂ) (ha : a ≠ 0) (horb : ∀ k : ℤ, a ≠ -(q ^ (2 * k + 1))) (n : ℕ) :
    1 + q ^ 5 / a * (q ^ 6) ^ n ≠ 0 := by
  intro h0
  apply horb (3 * (n : ℤ) + 2)
  have he : 2 * (3 * (n : ℤ) + 2) + 1 = ((6 * n + 5 : ℕ) : ℤ) := by push_cast; ring
  rw [he, zpow_natCast]
  have h1 : a + q ^ (6 * n + 5) = 0 := by
    have : a * (1 + q ^ 5 / a * (q ^ 6) ^ n) = 0 := by rw [h0, mul_zero]
    rw [show q ^ (6 * n + 5) = q ^ 5 * (q ^ 6) ^ n by ring]
    field_simp at this
    linear_combination this
  linear_combination h1

/-- (12.3.13) on the domain of Entry 12.3.7. -/
theorem identity_12_3_13 (q a : ℂ) (h : Domain q a) :
    1 - a * (∑' n : ℕ, q ^ (6 * n ^ 2 + 6 * n + 1) /
        (poch (-(a * q)) (q ^ 6) (n + 1) * poch (-(q ^ 5 / a)) (q ^ 6) (n + 1))) =
      ∑' n : ℕ, q ^ (6 * n ^ 2) /
        (poch (-(a * q)) (q ^ 6) (n + 1) * poch (-(q ^ 5 / a)) (q ^ 6) n) := by
  obtain ⟨hq, hq0, ha, horb⟩ := h
  exact aux_12_3_13 q a hq ha (factorA_ne_zero q a hq0 horb) (factorB_ne_zero q a ha horb)


open scoped BigOperators

private theorem domain_inv (q a : ℂ) (h : Domain q a) : Domain q (1/a) := by
  obtain ⟨hq,hq0,ha,horb⟩ := h
  refine ⟨hq,hq0,one_div_ne_zero ha,?_⟩
  intro k hk
  apply horb (-k-1)
  have he : 2*(-k-1)+1 = -(2*k+1) := by ring
  rw [he,zpow_neg]
  have hh := congrArg (fun z : ℂ => z⁻¹) hk
  simpa only [one_div,inv_inv,inv_neg] using hh

private theorem domain_shift (q a : ℂ) (h : Domain q a) :
    Domain q (a*q^2) := by
  obtain ⟨hq,hq0,ha,horb⟩ := h
  refine ⟨hq,hq0,mul_ne_zero ha (pow_ne_zero 2 hq0),?_⟩
  intro k hk
  apply horb (k-1)
  have hp : q^(2*(k-1)+1)*q^2 = q^(2*k+1) := by
    rw [← zpow_natCast q 2, ← zpow_add₀ hq0]
    congr 1
    push_cast
    ring
  apply mul_right_cancel₀ (pow_ne_zero 2 hq0)
  rw [hk,neg_mul,hp]

private theorem baseCubePow (Q : ℂ) (m : ℤ) :
    (Q^3)^m = Q^((3:ℤ)*m) := by
  rw [zpow_mul,zpow_ofNat]

private theorem orbit_shift (Q x : ℂ) (hQ0 : Q ≠ 0)
    (hx : ∀ m : ℤ, x ≠ Q^m) (r : ℤ) :
    ∀ m : ℤ, x*Q^r ≠ Q^m := by
  intro m hm
  apply hx (m-r)
  apply mul_right_cancel₀ (zpow_ne_zero r hQ0)
  rw [hm,← zpow_add₀ hQ0,sub_add_cancel]

private theorem orbit_complement (Q x : ℂ) (hQ0 : Q ≠ 0) (hx0 : x ≠ 0)
    (hx : ∀ m : ℤ, x ≠ Q^m) :
    ∀ m : ℤ, Q/x ≠ Q^m := by
  intro m hm
  apply hx (1-m)
  apply mul_left_cancel₀ (zpow_ne_zero m hQ0)
  calc
    Q^m*x = (Q/x)*x := by rw [hm]
    _ = Q := by field_simp [hx0]
    _ = Q^m*Q^(1-m) := by
      rw [← zpow_add₀ hQ0,show m+(1-m)=1 by ring,zpow_one]

private theorem orbit_poleFree (Q x : ℂ) (hQ0 : Q ≠ 0)
    (hx : ∀ m : ℤ, x ≠ Q^m) :
    ∀ m : ℤ, 1-x*Q^m ≠ 0 := by
  intro m hm
  apply hx (-m)
  apply mul_right_cancel₀ (zpow_ne_zero m hQ0)
  rw [← zpow_add₀ hQ0,neg_add_cancel,zpow_zero]
  exact (sub_eq_zero.mp hm).symm

private theorem orbit_cubePoleFree (Q x : ℂ) (hQ0 : Q ≠ 0)
    (hx : ∀ m : ℤ, x ≠ Q^m) :
    ∀ m : ℤ, 1-x*(Q^3)^m ≠ 0 := by
  intro m
  rw [baseCubePow]
  exact orbit_poleFree Q x hQ0 hx (3*m)

private theorem orbit_product_ne (Q x : ℂ) (hQ : ‖Q‖ < 1)
    (hQ0 : Q ≠ 0) (hx : ∀ m : ℤ, x ≠ Q^m) :
    pinf x Q ≠ 0 := by
  apply qPochhammerInfinity_ne_zero x Q hQ
  intro n
  simpa only [qPochhammerFactor,zpow_natCast] using
    orbit_poleFree Q x hQ0 hx (n : ℤ)

private theorem qPowOrbit_injective (Q : ℂ) (hQ : ‖Q‖ < 1)
    (hQ0 : Q ≠ 0) : Function.Injective (fun m : ℤ => Q^m) := by
  intro m n he
  change Q ^ m = Q ^ n at he
  have hn : ‖Q‖^m = ‖Q‖^n := by rw [← norm_zpow,← norm_zpow,he]
  exact zpow_right_injective₀ (norm_pos_iff.mpr hQ0) (ne_of_lt hQ) hn

private theorem powDisk (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

open RNotes.PartI.Chapter12.Entry_12_3_7_Rank (source)

/-- Cubic dissection of the rank sums, on the actual nonpole locus.
All three Watson parameters are at the base T=Q^3. -/
private theorem cubicRank (Q x : ℂ) (hQ : ‖Q‖ < 1)
    (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) (hx : ∀ m : ℤ, x ≠ Q^m) :
    source x (Q^3) + source (Q/x) (Q^3) - 1 -
      Q/(x*Q)*(source (x*Q) (Q^3)-1) =
      pinf Q Q ^ 2 /
        (pinf (Q^3) (Q^3)*pinf x Q*pinf (Q/x) Q) := by
  let T : ℂ := Q^3
  let y : ℂ := Q/x
  let z : ℂ := x*Q
  let w : ℂ := z*Q
  let E : ℂ := pinf T T
  have hT : ‖T‖ < 1 := powDisk Q hQ 3 (by decide)
  have hT0 : T ≠ 0 := pow_ne_zero 3 hQ0
  have hy0 : y ≠ 0 := div_ne_zero hQ0 hx0
  have hz0 : z ≠ 0 := mul_ne_zero hx0 hQ0
  have hw0 : w ≠ 0 := mul_ne_zero hz0 hQ0
  have hE0 : E ≠ 0 := eulerPochhammerInfinity_ne_zero T hT
  have hy : ∀ m : ℤ, y ≠ Q^m := orbit_complement Q x hQ0 hx0 hx
  have hz : ∀ m : ℤ, z ≠ Q^m := by
    simpa only [z,zpow_one] using orbit_shift Q x hQ0 hx 1
  have hw : ∀ m : ℤ, w ≠ Q^m := by
    simpa only [w,zpow_one] using orbit_shift Q z hQ0 hz 1
  have hxd : ∀ m : ℤ, 1-x*T^m ≠ 0 := orbit_cubePoleFree Q x hQ0 hx
  have hyd : ∀ m : ℤ, 1-y*T^m ≠ 0 := orbit_cubePoleFree Q y hQ0 hy
  have hzd : ∀ m : ℤ, 1-z*T^m ≠ 0 := orbit_cubePoleFree Q z hQ0 hz
  have hPx := orbit_product_ne Q x hQ hQ0 hx
  have hPy := orbit_product_ne Q y hQ hQ0 hy
  have hQ2 := powDisk Q hQ 2 (by decide)
  have hP1 := qPochhammerInfinity_ne_zero_of_norm_lt_one Q T hQ hT
  have hP2 := qPochhammerInfinity_ne_zero_of_norm_lt_one (Q^2) T hQ2 hT

  have hbase (m : ℤ) : T^m = Q^(3*m) := baseCubePow Q m
  have hζ : ∀ m : ℤ, Q ≠ T^m := by
    intro m hm
    have hh : Q^(1:ℤ) = Q^(3*m) := by
      rw [zpow_one,← hbase]
      exact hm
    have hn := qPowOrbit_injective Q hQ hQ0 hh
    omega
  have hpoles : ∀ m : ℤ, z ≠ Q*T^m ∧ z ≠ T^m/Q ∧
      z ≠ T^m ∧ z*Q ≠ T^m := by
    intro m
    have h1 : Q*T^m = Q^(1+3*m) := by
      rw [hbase,zpow_add₀ hQ0,zpow_one]
    have h2 : T^m/Q = Q^(3*m-1) := by
      rw [hbase,zpow_sub₀ hQ0,zpow_one]
    exact ⟨by rw [h1]; exact hz _,by rw [h2]; exact hz _,
      by rw [hbase]; exact hz _,by rw [hbase]; exact hw _⟩

  have hTy : T/y = w := by
    dsimp [T,y,w,z]
    field_simp [hQ0,hx0] <;> ring
  have hzQ : z/Q = x := by dsimp [z]; field_simp [hQ0]
  have hTQ : T/Q = Q^2 := by dsimp [T]; field_simp [hQ0] <;> ring
  have hTQ2 : T/(Q^2) = Q := by dsimp [T]; field_simp [hQ0] <;> ring
  have hQz : T*Q/z = y*Q^2 := by
    dsimp [T,z,y]
    field_simp [hQ0,hx0] <;> ring
  have hTz : T/z = y*Q := by
    dsimp [T,z,y]
    field_simp [hQ0,hx0] <;> ring
  have hTw : T/w = y := by
    dsimp [T,w,z,y]
    field_simp [hQ0,hx0] <;> ring
  have hw' : w = x*Q^2 := by dsimp [w,z]; ring
  have hneg3 : Q^(-3:ℤ) = T⁻¹ := by
    rw [show (-3:ℤ) = -(3:ℤ) by norm_num,zpow_neg,zpow_ofNat]
  have hcoef : Q*(pinf (Q^2) T*pinf (T/Q^2) T) /
      (pinf Q T*pinf (T/Q) T) = Q := by
    rw [hTQ,hTQ2]
    field_simp [hP1,hP2] <;> ring

  have hW := RNotes.PartIII.Chapter02.Entry_2_1_2.WatsonFor1237.watson_three_term
    T Q z hT hT0 hQ0 hz0 hζ hpoles
  change
    T * RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma w (Q^3) T +
    RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma (z/Q) (Q^(-3:ℤ)) T -
    Q*(pinf (Q^2) T*pinf (T/(Q^2)) T)/(pinf Q T*pinf (T/Q) T) *
      RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma z 1 T =
    (pinf Q T*pinf (T/Q) T*pinf (Q^2) T*pinf (T/(Q^2)) T*E*E) /
      (pinf (z/Q) T*pinf (T*Q/z) T*pinf z T*pinf (T/z) T*
        pinf w T*pinf (T/w) T) at hW
  rw [hcoef,hzQ,hneg3,hTQ,hTQ2,hQz,hTz,hTw] at hW

  have hEuler : pinf Q Q = pinf Q T*pinf (Q^2) T*E := by
    have h := RNotes.PartI.Chapter11.Entry_11_3_1.qPochhammerInfinity_residue_three Q Q hQ
    simpa only [show Q*Q=Q^2 by ring,show Q*Q^2=Q^3 by ring,T,E] using h
  have hSplitX : pinf x Q = pinf x T*pinf z T*pinf w T := by
    simpa only [z,hw',T] using
      RNotes.PartI.Chapter11.Entry_11_3_1.qPochhammerInfinity_residue_three x Q hQ
  have hSplitY : pinf y Q = pinf y T*pinf (y*Q) T*pinf (y*Q^2) T := by
    exact RNotes.PartI.Chapter11.Entry_11_3_1.qPochhammerInfinity_residue_three y Q hQ
  have hW' :
      T*RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma w T T +
        RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma x T⁻¹ T -
          Q*RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma z 1 T =
        pinf Q Q ^ 2/(pinf x Q*pinf y Q) := by
    calc
      _ = (pinf Q T*pinf (Q^2) T*pinf (Q^2) T*pinf Q T*E*E) /
        (pinf x T*pinf (y*Q^2) T*pinf z T*pinf (y*Q) T*pinf w T*pinf y T) := hW
      _ = _ := by rw [hEuler,hSplitX,hSplitY]; congr 1 <;> ring

  have hrx := RNotes.PartI.Chapter12.Entry_12_3_7_Rank.source_rank x T hT hT0 hx0 hxd
  have hry := RNotes.PartI.Chapter12.Entry_12_3_7_Rank.source_rank y T hT hT0 hy0 hyd
  have hrz := RNotes.PartI.Chapter12.Entry_12_3_7_Rank.source_rank z T hT hT0 hz0 hzd
  have hdy := RNotes.PartI.Chapter12.Entry_12_3_7_Rank.rank_minus_euler y T hT hT0 hy0 hyd
  have hdz := RNotes.PartI.Chapter12.Entry_12_3_7_Rank.rank_minus_euler z T hT hT0 hz0 hzd
  rw [← hry] at hdy
  rw [← hrz] at hdz
  change E*source y T-E = y*RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma y 1 T at hdy
  change E*source z T-E = z*RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma z 1 T at hdz
  have hA : T*RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma w T T =
      E*(source y T-1) := by
    rw [← hTy,RNotes.PartI.Chapter12.Entry_12_3_7_Rank.sigma_reflect y T hy0 hT0 hyd,← hdy]
    ring
  have hB : RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma x T⁻¹ T =
      E*source x T := by
    rw [RNotes.PartI.Chapter12.Entry_12_3_7_Rank.sigma_inv_rank x T hT0,← hrx]
  have hC : Q*RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma z 1 T =
      E*(Q/z*(source z T-1)) := by
    calc
      _ = Q/z*(z*RNotes.PartI.Chapter12.Entry_12_3_7_Rank.Sigma z 1 T) := by
        field_simp [hz0] <;> ring
      _ = _ := by rw [← hdz]; ring
  rw [hA,hB,hC] at hW'
  change source x T + source y T - 1 - Q/z*(source z T-1) =
    pinf Q Q ^ 2/(E*pinf x Q*pinf y Q)
  apply mul_left_cancel₀ hE0
  calc
    _ = E*(source y T-1)+E*source x T-E*(Q/z*(source z T-1)) := by ring
    _ = pinf Q Q ^ 2/(pinf x Q*pinf y Q) := hW'
    _ = _ := by field_simp [hE0,hPx,hPy] <;> ring

private theorem oddOrbit_to_even (q a : ℂ) (h : Domain q a) :
    ∀ m : ℤ, -(a*q) ≠ (q^2)^m := by
  obtain ⟨hq,hq0,ha,horb⟩ := h
  intro m hm
  apply horb (m-1)
  have hp : q^(2*(m-1)+1)*q = (q^2)^m := by
    calc
      _ = q^(2*(m-1)+1)*q^(1:ℤ) := by rw [zpow_one]
      _ = q^(2*m) := by rw [← zpow_add₀ hq0]; congr 1; ring
      _ = _ := by rw [zpow_mul,zpow_ofNat]
  apply mul_right_cancel₀ hq0
  calc
    a*q = -((q^2)^m) := by linear_combination -hm
    _ = -(q^(2*(m-1)+1))*q := by rw [neg_mul,hp]

private theorem sourceA (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    source (-(a*q)) (q^6) =
      ∑' n : ℕ, q^(6*n^2) /
        (poch (-(a*q)) (q^6) (n+1)*poch (-(q^5/a)) (q^6) n) := by
  unfold source
  rw [show q^6/(-(a*q)) = -(q^5/a) by field_simp [hq0,ha] <;> ring]
  apply tsum_congr
  intro n
  rw [← pow_mul]

private theorem sourceB (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    source (-(q/a)) (q^6) =
      ∑' n : ℕ, q^(6*n^2) /
        (poch (-(q/a)) (q^6) (n+1)*poch (-(a*q^5)) (q^6) n) := by
  unfold source
  rw [show q^6/(-(q/a)) = -(a*q^5) by field_simp [hq0,ha] <;> ring]
  apply tsum_congr
  intro n
  rw [← pow_mul]

private theorem sourceC (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    source (-(a*q^3)) (q^6) =
      ∑' n : ℕ, q^(6*n^2) /
        (poch (-(a*q^3)) (q^6) (n+1)*poch (-(q^3/a)) (q^6) n) := by
  unfold source
  rw [show q^6/(-(a*q^3)) = -(q^3/a) by field_simp [hq0,ha] <;> ring]
  apply tsum_congr
  intro n
  rw [← pow_mul]

private theorem centralTerm (q a : ℂ) (h : Domain q a) :
    q^2/(-(a*q^3))*(source (-(a*q^3)) (q^6)-1) =
      ∑' n : ℕ, q^(6*n^2+6*n+2) /
        (poch (-(a*q^3)) (q^6) (n+1)*poch (-(q^3/a)) (q^6) (n+1)) := by
  have hq0 := h.2.1
  have ha := h.2.2.1
  have hs := identity_12_3_13 q (a*q^2) (domain_shift q a h)
  rw [show a*q^2*q=a*q^3 by ring,
    show q^5/(a*q^2)=q^3/a by field_simp [hq0,ha] <;> ring] at hs
  rw [sourceC q a hq0 ha,← hs]
  have hshift :
      (∑' n : ℕ, q^(6*n^2+6*n+2) /
        (poch (-(a*q^3)) (q^6) (n+1)*poch (-(q^3/a)) (q^6) (n+1))) =
      q*(∑' n : ℕ, q^(6*n^2+6*n+1) /
        (poch (-(a*q^3)) (q^6) (n+1)*poch (-(q^3/a)) (q^6) (n+1))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show 6*n^2+6*n+2=(6*n^2+6*n+1)+1 by omega,pow_succ]
    ring
  rw [hshift]
  field_simp [hq0,ha] <;> ring

/-- Entry 12.3.7, (12.3.15). -/
theorem entry_12_3_7 (q a : ℂ) (h : Domain q a) :
    1 - a * (∑' n : ℕ, q ^ (6 * n ^ 2 + 6 * n + 1) /
          (poch (-(a * q)) (q ^ 6) (n + 1) * poch (-(q ^ 5 / a)) (q ^ 6) (n + 1))) -
        1 / a * (∑' n : ℕ, q ^ (6 * n ^ 2 + 6 * n + 1) /
          (poch (-(q / a)) (q ^ 6) (n + 1) * poch (-(a * q ^ 5)) (q ^ 6) (n + 1))) -
        (∑' n : ℕ, q ^ (6 * n ^ 2 + 6 * n + 2) /
          (poch (-(a * q ^ 3)) (q ^ 6) (n + 1) * poch (-(q ^ 3 / a)) (q ^ 6) (n + 1))) =
      pinf (q ^ 2) (q ^ 2) ^ 2 /
        (pinf (q ^ 6) (q ^ 6) * pinf (-(a * q)) (q ^ 2) * pinf (-(q / a)) (q ^ 2)) := by
  have hq := h.1
  have hq0 := h.2.1
  have ha := h.2.2.1
  have hmain := cubicRank (q^2) (-(a*q))
    (powDisk q hq 2 (by decide)) (pow_ne_zero 2 hq0)
    (neg_ne_zero.mpr (mul_ne_zero ha hq0)) (oddOrbit_to_even q a h)
  rw [show (q^2)^3=q^6 by ring,
    show q^2/(-(a*q))=-(q/a) by field_simp [hq0,ha] <;> ring,
    show (-(a*q))*q^2=-(a*q^3) by ring,
    sourceA q a hq0 ha,sourceB q a hq0 ha,centralTerm q a h] at hmain
  have hb := identity_12_3_13 q (1/a) (domain_inv q a h)
  rw [show 1/a*q=q/a by ring,
    show q^5/(1/a)=a*q^5 by field_simp [ha] <;> ring] at hb
  rw [← hb] at hmain
  rw [identity_12_3_13 q a h]
  linear_combination hmain

end RNotes.PartI.Chapter12.Entry_12_3_7


