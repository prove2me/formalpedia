-- Prove2me | Definitions.hex_fe.hex_82.Def_RNotes_Upstream_DedekindPhase
-- name    : RNotes_Upstream_DedekindPhase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:41:39.307972+00:00
-- url     : https://prove2.me/theorems/fe829239-05e8-5fd9-b825-0d1769bf4c61
-- title:
--   Lost Notebook formalization support module Upstream.DedekindPhase
-- statement:
--   Support module `RNotes.Upstream.DedekindPhase` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.DedekindPhase of the rnote repository at 10f18208.

import Definitions.hex_75.hex_b7.Def_RNotes_Upstream_DedekindSum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The Rademacher phase of the eta multiplier

For `γ = (a b; c d) ∈ SL₂(ℤ)` with `c > 0`, the phase `φ(γ) = (a + d)/c - 12 s(d, c)`. This file
proves the Euclidean step `φ(γ) = φ(γ₁) + q - 3` (`radPhi_step`), the closed forms of `φ` modulo
`3` and `4` (`radPhi_modThree`, `radPhi_modFour`), and the level congruence
`12 [(a + d)(1 - ℓ)/(12 ℓ c') + s(d, c') - s(d, ℓ c')] ∈ gcd(ℓ - 1, 12) ℤ`
(`twelve_mul_etaPhase_eq_gcd_mul`).

Source: the Dedekind-sum library inside the Prove2Me solution of
`rademacher_phi_level_congruence` (also `rademacher_phi_step`), as published in
`anthropics/fermats-last-theorem` (Apache-2.0). Copied with the platform wrappers removed and the
declarations moved into this namespace.
-/

set_option autoImplicit false

namespace RNotes.Upstream.DedekindSum

section Closures

lemma closure3 : ∀ A B C Q R : ZMod 3, A * R - (B - Q * A) * C = 1 →
    ((A + (C * Q + R)) * C - B * (C * Q + R) * (C ^ 2 - 1))
      - (((B - Q * A) + -C) * R - (-A) * (-C) * (R ^ 2 - 1)) - 3 - Q = 0 := by decide

lemma closure4_oo : ∀ A B T Q U : ZMod 4,
    A * (2 * U + 1) - (B - Q * A) * (2 * T + 1) = 1 →
    ((A + ((2 * T + 1) * Q + (2 * U + 1))) * (2 * T + 1)
        - B * ((2 * T + 1) * Q + (2 * U + 1)) * ((2 * T + 1) ^ 2 - 1) - 3 * (2 * T + 1) + 3)
      - (((B - Q * A) + -(2 * T + 1)) * (2 * U + 1)
        - (-A) * (-(2 * T + 1)) * ((2 * U + 1) ^ 2 - 1) - 3 * (2 * U + 1) + 3) - 3 - Q = 0 := by
  decide

lemma closure4_oe : ∀ A B T Q U : ZMod 4,
    A * (2 * U) - (B - Q * A) * (2 * T + 1) = 1 →
    ((A + ((2 * T + 1) * Q + 2 * U)) * (2 * T + 1)
        - B * ((2 * T + 1) * Q + 2 * U) * ((2 * T + 1) ^ 2 - 1) - 3 * (2 * T + 1) + 3)
      - (((B - Q * A) + -(2 * T + 1)) * (2 * U)
        - (-A) * (-(2 * T + 1)) * ((2 * U) ^ 2 - 1) + 3 * -(2 * T + 1)
        - 3 * (2 * U) * -(2 * T + 1))
      - 3 - Q = 0 := by decide

lemma closure4_eo : ∀ A B T Q U : ZMod 4,
    A * (2 * U + 1) - (B - Q * A) * (2 * T) = 1 →
    ((A + (2 * T * Q + (2 * U + 1))) * (2 * T)
        - B * (2 * T * Q + (2 * U + 1)) * ((2 * T) ^ 2 - 1)
        + 3 * (2 * T * Q + (2 * U + 1)) - 3 * (2 * T) * (2 * T * Q + (2 * U + 1)))
      - (((B - Q * A) + -(2 * T)) * (2 * U + 1)
        - (-A) * (-(2 * T)) * ((2 * U + 1) ^ 2 - 1) - 3 * (2 * U + 1) + 3) - 3 - Q = 0 := by
  decide

end Closures

section PhiDescent

theorem radPhi_descent_key (c : ℕ) (hc2 : 2 ≤ c) (a b d : ℤ)
    (hdet : a * d - b * c = 1) {q : ℤ} {rn : ℕ}
    (hd3 : d = c * q + rn) (hrnpos : 0 < rn) (_hrnc : rn < c) :
    ((a + d : ℤ) : ℚ) / c - 12 * dedekindSum d c
      = ((b - q * a + -(c : ℤ) : ℤ) : ℚ) / rn - 12 * dedekindSum (-(c : ℤ)) rn + 3 + q := by
  have hcpos : 0 < c := by omega
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hcpos.ne'
  have hr0 : (rn : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hrnpos.ne'
  have hdet3 : a * rn - (b - q * a) * c = 1 := by
    rw [hd3] at hdet
    linear_combination hdet
  have hcor : Nat.Coprime rn c := by
    have hgd : (Int.gcd (rn : ℤ) c : ℤ) ∣ a * rn - (b - q * a) * c :=
      dvd_sub (Dvd.dvd.mul_left (Int.gcd_dvd_left (rn : ℤ) c) a)
        (Dvd.dvd.mul_left (Int.gcd_dvd_right (rn : ℤ) c) (b - q * a))
    rw [hdet3] at hgd
    have hg1 : Int.gcd (rn : ℤ) c ∣ 1 := by exact_mod_cast hgd
    have hg2 : Int.gcd (rn : ℤ) c = 1 := Nat.dvd_one.mp hg1
    rwa [Int.gcd_natCast_natCast] at hg2

  have hper : dedekindSum d c = dedekindSum rn c := by
    have hd2 : d = (rn : ℤ) + q * c := by rw [hd3]; ring
    rw [hd2, dedekindSum_add_mul]

  have hrec := dedekindSum_add_dedekindSum rn c hrnpos hcpos hcor
  have hneg : dedekindSum (-(c : ℤ)) rn = -dedekindSum c rn := dedekindSum_neg c rn
  have hdetq : (a : ℚ) * rn - (b - q * a) * c = 1 := by exact_mod_cast hdet3
  have hrec12 : 12 * (c : ℚ) * rn * (dedekindSum rn c + dedekindSum c rn)
      = (rn : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1 - 3 * c * rn := by
    rw [hrec]
    field_simp
    ring
  rw [hper, hneg]
  push_cast
  rw [hd3]
  push_cast
  field_simp
  linear_combination (-1 : ℚ) * hrec12 + hdetq

theorem radPhi_descent_setup (c : ℕ) (hc2 : 2 ≤ c) (a b d : ℤ)
    (hdet : a * d - b * c = 1) :
    ∃ (q : ℤ) (rn : ℕ), d = c * q + rn ∧ 0 < rn ∧ rn < c ∧
      a * rn - (b - q * a) * c = 1 := by
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hcpos : (0 : ℤ) < c := by exact_mod_cast (by omega : 0 < c)
  refine ⟨d / c, (d % c).toNat, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg d hc0)]
    exact (Int.mul_ediv_add_emod d c).symm
  · have hr0 : 0 ≤ d % c := Int.emod_nonneg d hc0
    rcases eq_or_lt_of_le hr0 with h0 | h0
    · exfalso
      have hdvd : (c : ℤ) ∣ d := Int.dvd_of_emod_eq_zero h0.symm
      obtain ⟨e, he⟩ := hdvd
      have : (c : ℤ) * (a * e - b) = 1 := by rw [he] at hdet; linear_combination hdet
      have h1 : (c : ℤ) ∣ 1 := ⟨a * e - b, this.symm⟩
      have := Int.le_of_dvd one_pos h1
      omega
    · omega
  · have := Int.emod_lt_of_pos d hcpos
    omega
  · have hr : ((d % c).toNat : ℤ) = d % c := Int.toNat_of_nonneg (Int.emod_nonneg d hc0)
    have hd3 : d = c * (d / c) + ((d % c).toNat : ℤ) := by
      rw [hr]; exact (Int.mul_ediv_add_emod d c).symm
    rw [hd3] at hdet
    linear_combination hdet

theorem radPhi_modThree : ∀ (c : ℕ), 0 < c → ∀ a b d : ℤ, a * d - b * c = 1 →
    ∃ m : ℤ, ((a + d : ℤ) : ℚ) / c - 12 * dedekindSum d c
      = (((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) + 3 * m : ℤ) : ℚ) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc a b d hdet
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hc.ne') with h1 | h2
    · refine ⟨0, ?_⟩
      rw [← h1, dedekindSum_one_right]
      push_cast
      ring
    · have hc2 : 2 ≤ c := h2
      obtain ⟨q, rn, hd3, hrnpos, hrnc, hdet3⟩ := radPhi_descent_setup c hc2 a b d hdet
      have hkey := radPhi_descent_key c hc2 a b d hdet hd3 hrnpos hrnc
      obtain ⟨m0, hm0⟩ := ih rn hrnc hrnpos (b - q * a) (-a) (-(c : ℤ))
        (by linear_combination hdet3)
      have hdvd : (3 : ℤ) ∣ ((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1)
          - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)) - 3 - q) := by
        have h0 : (((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1)
            - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)) - 3 - q : ℤ)
            : ZMod 3) = 0 := by
          have hd3c : ((d : ℤ) : ZMod 3) = (c : ZMod 3) * ((q : ℤ) : ZMod 3) + (rn : ZMod 3) := by
            have h := congrArg (fun t : ℤ => (t : ZMod 3)) hd3
            push_cast at h ⊢
            exact h
          have hdetc : ((a : ℤ) : ZMod 3) * (rn : ZMod 3)
              - (((b : ℤ) : ZMod 3) - ((q : ℤ) : ZMod 3) * ((a : ℤ) : ZMod 3)) * (c : ZMod 3)
              = 1 := by
            have h := congrArg (fun t : ℤ => (t : ZMod 3)) hdet3
            push_cast at h ⊢
            linear_combination h
          push_cast
          rw [hd3c]
          linear_combination closure3 ((a : ℤ) : ZMod 3) ((b : ℤ) : ZMod 3) (c : ZMod 3)
            ((q : ℤ) : ZMod 3) (rn : ZMod 3) hdetc
        have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h0
        exact_mod_cast h1
      obtain ⟨j, hj⟩ := hdvd
      refine ⟨m0 - j, ?_⟩
      rw [hkey, hm0]
      have hjq := congrArg (fun t : ℤ => (t : ℚ)) hj
      push_cast at hjq ⊢
      linear_combination (-1 : ℚ) * hjq

theorem radPhi_modFour : ∀ (c : ℕ), 0 < c → ∀ a b d : ℤ, a * d - b * c = 1 →
    (Odd c → ∃ m : ℤ, ((a + d : ℤ) : ℚ) / c - 12 * dedekindSum d c
      = (((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) - 3 * c + 3 + 4 * m : ℤ) : ℚ)) ∧
    (Even c → ∃ m : ℤ, ((a + d : ℤ) : ℚ) / c - 12 * dedekindSum d c
      = (((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) + 3 * d - 3 * c * d + 4 * m : ℤ) : ℚ)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc a b d hdet
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hc.ne') with h1 | h2
    · constructor
      · intro _
        refine ⟨0, ?_⟩
        rw [← h1, dedekindSum_one_right]
        push_cast
        ring
      · intro he
        rw [← h1] at he
        exact absurd he (by decide)
    · have hc2 : 2 ≤ c := h2
      obtain ⟨q, rn, hd3, hrnpos, hrnc, hdet3⟩ := radPhi_descent_setup c hc2 a b d hdet
      have hkey := radPhi_descent_key c hc2 a b d hdet hd3 hrnpos hrnc
      have hdet4 : (b - q * a) * (-(c : ℤ)) - (-a) * rn = 1 := by linear_combination hdet3
      constructor
      ·
        intro hodd
        obtain ⟨tc, htc⟩ := hodd
        have hcc : ((c : ℕ) : ZMod 4) = 2 * ((tc : ℕ) : ZMod 4) + 1 := by
          have h := congrArg (fun t : ℕ => (t : ZMod 4)) htc
          push_cast at h
          linear_combination h
        rcases Nat.even_or_odd rn with hre | hro
        ·
          obtain ⟨m0, hm0⟩ := (ih rn hrnc hrnpos (b - q * a) (-a) (-(c : ℤ)) hdet4).2 hre
          obtain ⟨tu, htu⟩ := hre
          have hrr : ((rn : ℕ) : ZMod 4) = 2 * ((tu : ℕ) : ZMod 4) := by
            have h := congrArg (fun t : ℕ => (t : ZMod 4)) htu
            push_cast at h
            linear_combination h
          have hdvd : (4 : ℤ) ∣ ((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) - 3 * c + 3
              - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)
                 + 3 * (-(c : ℤ)) - 3 * rn * (-(c : ℤ))) - 3 - q) := by
            have h0 : (((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) - 3 * c + 3
                - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)
                   + 3 * (-(c : ℤ)) - 3 * rn * (-(c : ℤ))) - 3 - q : ℤ) : ZMod 4) = 0 := by
              have hd3c : ((d : ℤ) : ZMod 4)
                  = (c : ZMod 4) * ((q : ℤ) : ZMod 4) + (rn : ZMod 4) := by
                have h := congrArg (fun t : ℤ => (t : ZMod 4)) hd3
                push_cast at h ⊢
                exact h
              have hdetc : ((a : ℤ) : ZMod 4) * (2 * ((tu : ℕ) : ZMod 4))
                  - (((b : ℤ) : ZMod 4) - ((q : ℤ) : ZMod 4) * ((a : ℤ) : ZMod 4))
                    * (2 * ((tc : ℕ) : ZMod 4) + 1) = 1 := by
                have h := congrArg (fun t : ℤ => (t : ZMod 4)) hdet3
                push_cast at h
                rw [hcc, hrr] at h
                linear_combination h
              push_cast
              rw [hd3c, hcc, hrr]
              linear_combination closure4_oe ((a : ℤ) : ZMod 4) ((b : ℤ) : ZMod 4)
                ((tc : ℕ) : ZMod 4) ((q : ℤ) : ZMod 4) ((tu : ℕ) : ZMod 4) hdetc
            have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h0
            exact_mod_cast h1
          obtain ⟨j, hj⟩ := hdvd
          refine ⟨m0 - j, ?_⟩
          rw [hkey, hm0]
          have hjq := congrArg (fun t : ℤ => (t : ℚ)) hj
          push_cast at hjq ⊢
          linear_combination (-1 : ℚ) * hjq
        ·
          obtain ⟨m0, hm0⟩ := (ih rn hrnc hrnpos (b - q * a) (-a) (-(c : ℤ)) hdet4).1 hro
          obtain ⟨tu, htu⟩ := hro
          have hrr : ((rn : ℕ) : ZMod 4) = 2 * ((tu : ℕ) : ZMod 4) + 1 := by
            have h := congrArg (fun t : ℕ => (t : ZMod 4)) htu
            push_cast at h
            linear_combination h
          have hdvd : (4 : ℤ) ∣ ((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) - 3 * c + 3
              - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)
                 - 3 * rn + 3) - 3 - q) := by
            have h0 : (((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) - 3 * c + 3
                - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)
                   - 3 * rn + 3) - 3 - q : ℤ) : ZMod 4) = 0 := by
              have hd3c : ((d : ℤ) : ZMod 4)
                  = (c : ZMod 4) * ((q : ℤ) : ZMod 4) + (rn : ZMod 4) := by
                have h := congrArg (fun t : ℤ => (t : ZMod 4)) hd3
                push_cast at h ⊢
                exact h
              have hdetc : ((a : ℤ) : ZMod 4) * (2 * ((tu : ℕ) : ZMod 4) + 1)
                  - (((b : ℤ) : ZMod 4) - ((q : ℤ) : ZMod 4) * ((a : ℤ) : ZMod 4))
                    * (2 * ((tc : ℕ) : ZMod 4) + 1) = 1 := by
                have h := congrArg (fun t : ℤ => (t : ZMod 4)) hdet3
                push_cast at h
                rw [hcc, hrr] at h
                linear_combination h
              push_cast
              rw [hd3c, hcc, hrr]
              linear_combination closure4_oo ((a : ℤ) : ZMod 4) ((b : ℤ) : ZMod 4)
                ((tc : ℕ) : ZMod 4) ((q : ℤ) : ZMod 4) ((tu : ℕ) : ZMod 4) hdetc
            have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h0
            exact_mod_cast h1
          obtain ⟨j, hj⟩ := hdvd
          refine ⟨m0 - j, ?_⟩
          rw [hkey, hm0]
          have hjq := congrArg (fun t : ℤ => (t : ℚ)) hj
          push_cast at hjq ⊢
          linear_combination (-1 : ℚ) * hjq
      ·
        intro heven
        obtain ⟨tc, htc⟩ := heven
        have hcc : ((c : ℕ) : ZMod 4) = 2 * ((tc : ℕ) : ZMod 4) := by
          have h := congrArg (fun t : ℕ => (t : ZMod 4)) htc
          push_cast at h
          linear_combination h
        have hro : Odd rn := by
          rcases Nat.even_or_odd rn with hre | hro
          · exfalso
            obtain ⟨u, hu⟩ := hre
            have h := congrArg (fun t : ℤ => (t : ZMod 2)) hdet3
            push_cast at h
            have hrn2 : ((rn : ℕ) : ZMod 2) = ((u : ℕ) : ZMod 2) + ((u : ℕ) : ZMod 2) := by
              have h' := congrArg (fun t : ℕ => (t : ZMod 2)) hu
              push_cast at h'
              exact h'
            have hc2' : ((c : ℕ) : ZMod 2) = ((tc : ℕ) : ZMod 2) + ((tc : ℕ) : ZMod 2) := by
              have h' := congrArg (fun t : ℕ => (t : ZMod 2)) htc
              push_cast at h'
              exact h'
            rw [hrn2, hc2'] at h
            exact (by decide : ∀ A B Q U T : ZMod 2,
              A * (U + U) - (B - Q * A) * (T + T) = 1 → False)
              ((a : ℤ) : ZMod 2) ((b : ℤ) : ZMod 2) ((q : ℤ) : ZMod 2)
              ((u : ℕ) : ZMod 2) ((tc : ℕ) : ZMod 2) h
          · exact hro
        obtain ⟨m0, hm0⟩ := (ih rn hrnc hrnpos (b - q * a) (-a) (-(c : ℤ)) hdet4).1 hro
        obtain ⟨tu, htu⟩ := hro
        have hrr : ((rn : ℕ) : ZMod 4) = 2 * ((tu : ℕ) : ZMod 4) + 1 := by
          have h := congrArg (fun t : ℕ => (t : ZMod 4)) htu
          push_cast at h
          linear_combination h
        have hdvd : (4 : ℤ) ∣ ((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) + 3 * d - 3 * c * d
            - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)
               - 3 * rn + 3) - 3 - q) := by
          have h0 : (((a + d) * c - b * d * ((c : ℤ) ^ 2 - 1) + 3 * d - 3 * c * d
              - ((b - q * a + -(c : ℤ)) * rn - (-a) * (-(c : ℤ)) * ((rn : ℤ) ^ 2 - 1)
                 - 3 * rn + 3) - 3 - q : ℤ) : ZMod 4) = 0 := by
            have hd3c : ((d : ℤ) : ZMod 4)
                = (c : ZMod 4) * ((q : ℤ) : ZMod 4) + (rn : ZMod 4) := by
              have h := congrArg (fun t : ℤ => (t : ZMod 4)) hd3
              push_cast at h ⊢
              exact h
            have hdetc : ((a : ℤ) : ZMod 4) * (2 * ((tu : ℕ) : ZMod 4) + 1)
                - (((b : ℤ) : ZMod 4) - ((q : ℤ) : ZMod 4) * ((a : ℤ) : ZMod 4))
                  * (2 * ((tc : ℕ) : ZMod 4)) = 1 := by
              have h := congrArg (fun t : ℤ => (t : ZMod 4)) hdet3
              push_cast at h
              rw [hcc, hrr] at h
              linear_combination h
            push_cast
            rw [hd3c, hcc, hrr]
            linear_combination closure4_eo ((a : ℤ) : ZMod 4) ((b : ℤ) : ZMod 4)
              ((tc : ℕ) : ZMod 4) ((q : ℤ) : ZMod 4) ((tu : ℕ) : ZMod 4) hdetc
          have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h0
          exact_mod_cast h1
        obtain ⟨j, hj⟩ := hdvd
        refine ⟨m0 - j, ?_⟩
        rw [hkey, hm0]
        have hjq := congrArg (fun t : ℤ => (t : ℚ)) hj
        push_cast at hjq ⊢
        linear_combination (-1 : ℚ) * hjq

end PhiDescent

theorem twelve_mul_etaPhase_eq_gcd_mul (ℓ c' : ℕ) (hℓ : 1 ≤ ℓ) (a d : ℤ)
    (h1 : a * d ≡ 1 [ZMOD (ℓ * c' : ℕ)]) :
    ∃ z : ℤ, 12 * (((a + d : ℤ) : ℚ) * (1 - (ℓ : ℚ)) / (12 * ((ℓ * c' : ℕ) : ℚ))
        + dedekindSum d c' - dedekindSum d (ℓ * c'))
      = ((Nat.gcd (ℓ - 1) 12 : ℕ) : ℚ) * z := by
  rcases Nat.eq_zero_or_pos c' with rfl | hc'pos
  · refine ⟨0, ?_⟩
    rw [Nat.mul_zero, dedekindSum_zero_right]
    push_cast
    norm_num
  · have hcpos : 0 < ℓ * c' := Nat.mul_pos hℓ hc'pos
    have hcq : ((ℓ * c' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hcpos.ne'
    have hlq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega : ℓ ≠ 0)
    have hc'q : (c' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hc'pos.ne'

    obtain ⟨e, he⟩ := Int.modEq_iff_dvd.1 h1
    set b : ℤ := -e with hb
    have hdet : a * d - b * (ℓ * c' : ℕ) = 1 := by
      rw [hb]
      linear_combination -he
    have hdet' : a * d - (b * ℓ) * (c' : ℕ) = 1 := by
      rw [← hdet]
      push_cast
      ring

    obtain ⟨m3, hm3⟩ := radPhi_modThree (ℓ * c') hcpos a b d hdet
    obtain ⟨m3', hm3'⟩ := radPhi_modThree c' hc'pos a (b * ℓ) d hdet'
    set P3 : ℤ := (a + d) * (ℓ * c' : ℕ) - b * d * (((ℓ * c' : ℕ) : ℤ) ^ 2 - 1) with hP3
    set P3' : ℤ := (a + d) * (c' : ℕ) - (b * ℓ) * d * (((c' : ℕ) : ℤ) ^ 2 - 1) with hP3'
    set X : ℤ := (P3 + 3 * m3) - (P3' + 3 * m3') with hX

    have hbridge : 12 * (((a + d : ℤ) : ℚ) * (1 - (ℓ : ℚ)) / (12 * ((ℓ * c' : ℕ) : ℚ))
        + dedekindSum d c' - dedekindSum d (ℓ * c'))
        = (((a + d : ℤ) : ℚ) / (ℓ * c' : ℕ) - 12 * dedekindSum d (ℓ * c'))
          - (((a + d : ℤ) : ℚ) / (c' : ℕ) - 12 * dedekindSum d c') := by
      field_simp
      push_cast
      ring
    have hXq : 12 * (((a + d : ℤ) : ℚ) * (1 - (ℓ : ℚ)) / (12 * ((ℓ * c' : ℕ) : ℚ))
        + dedekindSum d c' - dedekindSum d (ℓ * c')) = (X : ℚ) := by
      rw [hbridge, hm3, hm3', hX]
      push_cast
      ring

    set k : ℕ := Nat.gcd (ℓ - 1) 12 with hk
    have hkl : (k : ℤ) ∣ ((ℓ : ℤ) - 1) := by
      have h' : (k : ℤ) ∣ ((ℓ - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
      rwa [Nat.cast_sub hℓ, Nat.cast_one] at h'
    have hk12 : (k : ℤ) ∣ 12 := by
      exact_mod_cast Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (ℓ - 1) 12)

    have hX3 : X = ((ℓ : ℤ) - 1) * ((a + d) * c' - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1))
        + 3 * (m3 - m3') := by
      rw [hX, hP3, hP3']
      push_cast
      ring
    have hdvd4X : (k : ℤ) ∣ 4 * X := by
      rw [hX3]
      have : (4 : ℤ) * (((ℓ : ℤ) - 1) * ((a + d) * c' - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1))
          + 3 * (m3 - m3'))
          = ((ℓ : ℤ) - 1) * (4 * ((a + d) * c' - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1)))
            + 12 * (m3 - m3') := by ring
      rw [this]
      exact dvd_add (Dvd.dvd.mul_right hkl _) (Dvd.dvd.mul_right hk12 _)

    have hdvd3X : (k : ℤ) ∣ 3 * X := by
      rcases Nat.even_or_odd ℓ with hle | hlo
      ·
        have hlodd : Odd (ℓ - 1) := by
          obtain ⟨t, ht⟩ := hle
          exact ⟨t - 1, by omega⟩
        have hk2 : ¬ 2 ∣ k := by
          intro h2
          have : 2 ∣ ℓ - 1 := h2.trans (Nat.gcd_dvd_left _ _)
          rw [Nat.odd_iff] at hlodd
          omega
        have hco2 : Nat.Coprime k 2 := by
          rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right k 2) with h | h
          · exact h
          · exact absurd (h ▸ Nat.gcd_dvd_left k 2) hk2
        have hco4 : Nat.Coprime k 4 := by
          have h22 : Nat.Coprime k (2 ^ 2) := Nat.Coprime.pow_right 2 hco2
          norm_num at h22
          exact h22
        have hk3 : (k : ℤ) ∣ 3 := by
          have : k ∣ 3 := (Nat.Coprime.dvd_of_dvd_mul_right hco4)
            (by rw [show (3 * 4 : ℕ) = 12 from rfl]; exact Nat.gcd_dvd_right (ℓ - 1) 12)
          exact_mod_cast Int.natCast_dvd_natCast.2 this
        exact Dvd.dvd.mul_right hk3 X
      ·
        rcases Nat.even_or_odd c' with hc'e | hc'o
        ·
          have hce : Even (ℓ * c') := hc'e.mul_left ℓ
          obtain ⟨m4, hm4⟩ := (radPhi_modFour (ℓ * c') hcpos a b d hdet).2 hce
          obtain ⟨m4', hm4'⟩ := (radPhi_modFour c' hc'pos a (b * ℓ) d hdet').2 hc'e
          have he1 : P3 + 3 * m3
              = (a + d) * (ℓ * c' : ℕ) - b * d * (((ℓ * c' : ℕ) : ℤ) ^ 2 - 1)
                + 3 * d - 3 * (ℓ * c' : ℕ) * d + 4 * m4 := by
            exact Int.cast_injective (hm3.symm.trans hm4)
          have he2 : P3' + 3 * m3'
              = (a + d) * (c' : ℕ) - (b * ℓ) * d * (((c' : ℕ) : ℤ) ^ 2 - 1)
                + 3 * d - 3 * (c' : ℕ) * d + 4 * m4' := by
            exact Int.cast_injective (hm3'.symm.trans hm4')
          have hX4 : X = ((ℓ : ℤ) - 1) * ((a + d) * c'
              - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1) - 3 * d * c') + 4 * (m4 - m4') := by
            rw [hX, he1, he2]
            push_cast
            ring
          rw [hX4]
          have : (3 : ℤ) * (((ℓ : ℤ) - 1) * ((a + d) * c'
              - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1) - 3 * d * c') + 4 * (m4 - m4'))
              = ((ℓ : ℤ) - 1) * (3 * ((a + d) * c'
                - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1) - 3 * d * c')) + 12 * (m4 - m4') := by
            ring
          rw [this]
          exact dvd_add (Dvd.dvd.mul_right hkl _) (Dvd.dvd.mul_right hk12 _)
        ·
          have hco : Odd (ℓ * c') := hlo.mul hc'o
          obtain ⟨m4, hm4⟩ := (radPhi_modFour (ℓ * c') hcpos a b d hdet).1 hco
          obtain ⟨m4', hm4'⟩ := (radPhi_modFour c' hc'pos a (b * ℓ) d hdet').1 hc'o
          have he1 : P3 + 3 * m3
              = (a + d) * (ℓ * c' : ℕ) - b * d * (((ℓ * c' : ℕ) : ℤ) ^ 2 - 1)
                - 3 * (ℓ * c' : ℕ) + 3 + 4 * m4 := by
            exact Int.cast_injective (hm3.symm.trans hm4)
          have he2 : P3' + 3 * m3'
              = (a + d) * (c' : ℕ) - (b * ℓ) * d * (((c' : ℕ) : ℤ) ^ 2 - 1)
                - 3 * (c' : ℕ) + 3 + 4 * m4' := by
            exact Int.cast_injective (hm3'.symm.trans hm4')
          have hX4 : X = ((ℓ : ℤ) - 1) * ((a + d) * c'
              - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1) - 3 * c') + 4 * (m4 - m4') := by
            rw [hX, he1, he2]
            push_cast
            ring
          rw [hX4]
          have : (3 : ℤ) * (((ℓ : ℤ) - 1) * ((a + d) * c'
              - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1) - 3 * c') + 4 * (m4 - m4'))
              = ((ℓ : ℤ) - 1) * (3 * ((a + d) * c'
                - b * d * ((ℓ : ℤ) * (c' : ℤ) ^ 2 + 1) - 3 * c')) + 12 * (m4 - m4') := by
            ring
          rw [this]
          exact dvd_add (Dvd.dvd.mul_right hkl _) (Dvd.dvd.mul_right hk12 _)

    have hdvdX : (k : ℤ) ∣ X := by
      have h4 : (4 : ℤ) * X - 3 * X = X := by ring
      rw [← h4]
      exact dvd_sub hdvd4X hdvd3X
    obtain ⟨z, hz⟩ := hdvdX
    refine ⟨z, ?_⟩
    rw [hXq, hz]
    push_cast
    ring

theorem radPhi_step (c r : ℕ) (hc : 0 < c) (hr : 0 < r) (a b d q : ℤ)
    (hrd : (r : ℤ) = q * c - d) (hdet : a * d - b * c = 1) :
    ((a + d : ℤ) : ℚ) / c - 12 * dedekindSum d c
      = ((q * a - b + c : ℤ) : ℚ) / r - 12 * dedekindSum c r + q - 3 := by
  have hdet1 : (q * a - b) * c - a * r = 1 := by
    rw [hrd]
    linear_combination hdet
  have hcor : Nat.Coprime r c := by
    have hgd : (Int.gcd (r : ℤ) c : ℤ) ∣ (q * a - b) * c - a * r :=
      dvd_sub (Dvd.dvd.mul_left (Int.gcd_dvd_right (r : ℤ) c) (q * a - b))
        (Dvd.dvd.mul_left (Int.gcd_dvd_left (r : ℤ) c) a)
    rw [hdet1] at hgd
    have hg1 : Int.gcd (r : ℤ) c ∣ 1 := by exact_mod_cast hgd
    have hg2 : Int.gcd (r : ℤ) c = 1 := Nat.dvd_one.mp hg1
    rwa [Int.gcd_natCast_natCast] at hg2
  have hd : d = -(r : ℤ) + q * c := by linear_combination hrd
  have hper : dedekindSum d c = -dedekindSum r c := by
    rw [hd, dedekindSum_add_mul, dedekindSum_neg]
  have hrec := dedekindSum_add_dedekindSum r c hr hc hcor
  have hrec12 : 12 * (r : ℚ) * c * (dedekindSum r c + dedekindSum c r)
      = (r : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1 - 3 * r * c := by
    rw [hrec]
    field_simp
    ring
  have hdetq : ((q : ℚ) * a - b) * c - a * r = 1 := by exact_mod_cast hdet1
  rw [hper]
  push_cast
  rw [hd]
  push_cast
  field_simp
  linear_combination hrec12 - hdetq

theorem radPhi_base (a d : ℤ) :
    ((a + d : ℤ) : ℚ) / ((1 : ℕ) : ℚ) - 12 * dedekindSum d 1 = (a : ℚ) + d := by
  rw [dedekindSum_one_right]
  push_cast
  ring

end RNotes.Upstream.DedekindSum


