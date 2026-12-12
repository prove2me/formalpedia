-- Prove2me | Definitions.hex_ef.hex_f3.Def_HeilGiraudinConfiguration
-- name    : HeilGiraudinConfiguration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:41:37.252829+00:00
-- url     : https://prove2.me/theorems/eff3459e-95a0-5de5-916a-0644fcfac8d4
-- title:
--   Heilbronn Giraudin module GiraudinConfiguration
-- statement:
--   Module `GiraudinConfiguration` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinConfiguration.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_e4.hex_50.Def_HeilGiraudinSampleLaw
import Definitions.hex_e9.hex_6b.Def_HeilGiraudinScales

/-! Bridge the uniformly normalized deletion estimate to the finite alteration
construction. -/
namespace Heilbronn.Giraudin

open OAI.Problem355 Heilbronn.Interpolation

variable {γ : ℝ}

noncomputable section
set_option exponentiation.threshold 1000000
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- A strict normalized deletion budget below one yields a planar configuration
of the exact floored sample size. Prime and auxiliary-law inputs are explicit,
so the combinatorial bridge is independently checkable. -/
theorem exists_giraudin_configuration_of_small_budget
    {r b q : ℕ} [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)]
    (hγ : 0 ≤ γ) (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ))
    (hτq : sampleCutoff r b < (q : ℤ))
    (hc : (giraudinMainModulus r b).Coprime q)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    (hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2))
    (hsmall :
      16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) +
        4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
          ((r : ℝ)^(2 * γ) / (r : ℝ)^2) < 1) :
    ∃ P : Finset Point,
      P.card = sampleCount γ r b q ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P
        ((cutoff r b : ℝ) / (16 * (liftBoxSize r b q : ℝ)^3)) := by
  let m := sampleCount γ r b q
  have hm : 0 < m := sampleCount_pos
    (realSampleSize_ge_one (by omega) (by omega) (by omega) hγ)
  have htotal := giraudin_floor_total_deletion_scale (r := r) (b := b) (q := q)
    hr (by omega) (by omega) hγ hC
  let pairTerm : ℝ :=
    (Nat.choose (2 * m) 2 : ℝ) / m *
      (8 * ((giraudinMainModulus r b : ℝ) * q)^6 /
        (liftBoxSize r b q : ℝ)^3)
  let tripleTerm : ℝ :=
    (Nat.choose (2 * m) 3 : ℝ) / m *
      ((33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
        (giraudinMainModulus r b : ℝ) /
        ((liftBoxSize r b q : ℝ)^3 * (r : ℝ)^3))
  have hnorm : pairTerm + tripleTerm < 1 := by
    dsimp [pairTerm, tripleTerm, m] at htotal ⊢
    exact lt_of_le_of_lt htotal hsmall
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbudget :
      (Nat.choose (2 * m) 2 : ℝ) *
          (8 * (((giraudinMainModulus r b * q : ℕ) : ℝ)^6 /
            (liftBoxSize r b q : ℝ)^3)) +
        (Nat.choose (2 * m) 3 : ℝ) *
          ((33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
            (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
            (giraudinMainModulus r b : ℝ) /
            ((liftBoxSize r b q : ℝ)^3 * (r : ℝ)^3)) <
        ((2 * m - m + 1 : ℕ) : ℝ) := by
    have hmul : (m : ℝ) * (pairTerm + tripleTerm) < m := by
      simpa using (mul_lt_mul_of_pos_left hnorm hmR)
    have hNnat : 0 < liftBoxSize r b q := by
      have hrpos : 0 < r := by omega
      have hbpos : 0 < b := by omega
      have hqpos : 0 < q := by omega
      unfold liftBoxSize liftMultiplicity giraudinMainModulus
      positivity
    have hNpos : (0 : ℝ) < (liftBoxSize r b q : ℝ) := by
      exact_mod_cast hNnat
    have hcalc :
        (Nat.choose (2 * m) 2 : ℝ) *
            (8 * (((giraudinMainModulus r b * q : ℕ) : ℝ)^6 /
              (liftBoxSize r b q : ℝ)^3)) +
          (Nat.choose (2 * m) 3 : ℝ) *
            ((33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
              (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
              (giraudinMainModulus r b : ℝ) /
              ((liftBoxSize r b q : ℝ)^3 * (r : ℝ)^3)) =
          (m : ℝ) * (pairTerm + tripleTerm) := by
      dsimp [pairTerm, tripleTerm]
      push_cast
      field_simp [hmR.ne', hNpos.ne']
    rw [hcalc]
    have hmcast : (m : ℝ) < ((2 * m - m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m < 2 * m - m + 1)
    exact hmul.trans hmcast
  have hL : 0 < liftMultiplicity r b q := by
    unfold liftMultiplicity
    have : 0 < r := by omega
    have : 0 < b := by omega
    have : 0 < q := by omega
    positivity
  obtain ⟨_z, P, hcard, hsquare, harea⟩ :=
    exists_sample_point_set_of_budget (L := liftMultiplicity r b q)
      hr hrb hlo hhi hL hparam hwidth hτq hc aux
      (Finset.univ : Finset (Fin (2 * m))) m (by simp; omega)
      (by
        have hsub : 2 * m - m = m := by omega
        rw [hsub] at hbudget
        simpa only [Finset.card_univ, Fintype.card_fin, liftBoxSize, hsub,
          Nat.cast_add, Nat.cast_sub, Nat.cast_mul, ← mul_div_assoc] using hbudget)
  refine ⟨P, ?_, hsquare, ?_⟩
  · simpa [m] using hcard
  · simpa [sampleCutoff, cutoff, liftBoxSize] using harea

end

/-- For every sufficiently large prime source parameter, Bertrand primes for
both stages and the uniform budget theorem instantiate the conditional
alteration bridge. -/
theorem exists_giraudin_configuration_for_large_prime (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2)) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → Nat.Prime r →
      ∃ b q : ℕ, Nat.Prime b ∧ Nat.Prime q ∧
        giraudinPrimeSearchBound r < b ∧ b ≤ 2 * giraudinPrimeSearchBound r ∧
        giraudinMainModulus r b ^ 6 < q ∧ q ≤ 2 * giraudinMainModulus r b ^ 6 ∧
        ∃ P : Finset Point,
          P.card = sampleCount γ r b q ∧ pointsInUnitSquare P ∧
          triangleAreasAtLeast P
            ((r : ℝ)^(2 * γ) / (64 * (P.card : ℝ)^2)) := by
  obtain ⟨R, hR5, hthreshold⟩ := exists_uniform_giraudin_budget_threshold hγ₁ hC
  refine ⟨R, ?_⟩
  intro r hr hprime
  have hr5 : 5 ≤ r := le_trans hR5 hr
  have hrpos : 0 < r := by omega
  obtain ⟨b, hbprime, hblo, hbhi, hwidthB⟩ :=
    exists_giraudin_auxiliary_prime r hrpos
  have hrb : r < b := by
    have hM : 1 ≤ giraudinRowWidth r := by
      unfold giraudinRowWidth
      have hrpow : 0 < r ^ 3 := pow_pos (by omega) _
      nlinarith
    have hle : r ≤ r * giraudinRowWidth r := by
      simpa using Nat.mul_le_mul_left r hM
    exact lt_of_le_of_lt hle hwidthB
  let h := giraudinMainModulus r b
  have hh10 : 10 ≤ h := by
    have hbase : 1 ≤ r * b := by nlinarith
    have hpw : 0 < (r * b)^1258 := pow_pos (by omega) _
    unfold h giraudinMainModulus
    rw [show 1259 = 1 + 1258 by norm_num, pow_add, pow_one]
    have hfactor : 2 ≤ r * (r * b) := by nlinarith
    nlinarith [Nat.mul_le_mul_left (r * (r * b)) (Nat.succ_le_of_lt hpw)]
  obtain ⟨q, hq, hqlo, hqhi, hcop, hdensity⟩ :=
    exists_giraudin_slab_prime h hh10
  let _ir : Fact r.Prime := ⟨hprime⟩
  let _ib : Fact b.Prime := ⟨hbprime⟩
  let _iq : Fact q.Prime := ⟨hq⟩
  have hne : NeZero h := ⟨by
    dsimp [h, giraudinMainModulus]
    positivity⟩
  let _ih : NeZero (giraudinMainModulus r b) := hne
  let aux : OAI.Problem355.AuxiliarySampling.Law q (2 * h) :=
    Classical.choice
      (@OAI.Problem355.AuxiliarySampling.nonempty_slab_law q (2 * h) ⟨hq⟩
        (by omega) hdensity)
  have hsmall := hthreshold r b q hr hblo hbhi (by omega) (by omega)
  have hwindow := cutoff_window (r := r) (b := b) (q := q)
    (by omega) (by omega) (by omega)
  obtain ⟨P, hcard, hsquare, harea⟩ :=
    exists_giraudin_configuration_of_small_budget
      (r := r) (b := b) (q := q) hγ hr5 hrb hblo hbhi (by omega)
      hwindow.2.1 hwindow.2.2 hcop aux hC hsmall
  have hmpos : 0 < sampleCount γ r b q := sampleCount_pos
    (realSampleSize_ge_one (by omega) (by omega) (by omega) hγ)
  have hfloor := giraudin_floor_area_bound (r := r) (b := b) (q := q)
    hr5 (by omega) (by omega) hmpos
  have hfloor' : (r : ℝ)^(2 * γ) /
      (64 * (P.card : ℝ)^2) ≤
        (cutoff r b : ℝ) / (16 * (liftBoxSize r b q : ℝ)^3) := by
    simpa [hcard] using hfloor
  have harea' : triangleAreasAtLeast P
      ((r : ℝ)^(2 * γ) / (64 * (P.card : ℝ)^2)) := by
    unfold triangleAreasAtLeast at harea ⊢
    intro p hp q' hq' s hs hpq hps hqs
    exact le_trans hfloor' (harea p hp q' hq' s hs hpq hps hqs)
  exact ⟨b, q, hbprime, hq, hblo, hbhi, hqlo, hqhi,
    P, hcard, hsquare, harea'⟩

#print axioms exists_giraudin_configuration_of_small_budget
#print axioms exists_giraudin_configuration_for_large_prime

end Heilbronn.Giraudin


