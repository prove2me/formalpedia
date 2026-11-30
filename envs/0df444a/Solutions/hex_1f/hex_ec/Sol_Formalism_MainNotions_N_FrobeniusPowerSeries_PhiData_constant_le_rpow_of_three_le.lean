-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.constant_le_rpow_of_three_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:49.243496+00:00
-- url     : https://prove2.me/submissions/6cc52616-0f09-428d-9886-34ca72b1dae8

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_9d.hex_cb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isUnit_eps
import Theorems.hex_66.hex_e7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_first_partial_unit_eq_exp
import Theorems.hex_34.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
private theorem addVal_l_eq_eO (hl0 : (l : O) ≠ 0) :
    IsDiscreteValuationRing.addVal O (l : O) = (eO (O := O) l : ℕ∞) := by
  unfold eO
  rw [ENat.coe_toNat]
  rwa [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]
private theorem addVal_natCast_eq_of_l_mem_maximalIdeal (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0)
    (n : ℕ) (hn : n ≠ 0) :
    IsDiscreteValuationRing.addVal O (n : O) = ((eO (O := O) l * padicValNat l n : ℕ) : ℕ∞) := by
  have hp : l.Prime := Fact.out
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hp.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero l)
  have hcop : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hunit : IsUnit (m : O) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    obtain ⟨a, b, hab⟩ := (Nat.Coprime.isCoprime hcop).map (Int.castRingHom O)
    simp only [eq_intCast, Int.cast_natCast] at hab
    have h1 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [← hab]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ hmem)
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  push_cast
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_eq_zero_iff.2 hunit, addVal_l_eq_eO hϖ hl0,
    padicValNat.mul (pow_ne_zero _ hp.ne_zero) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm]
  simp [nsmul_eq_mul, mul_comm]
private theorem natCast_ne_zero_of_l_mem_maximalIdeal (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0)
    (n : ℕ) (hn : n ≠ 0) : (n : O) ≠ 0 := by
  intro h
  have h2 := addVal_natCast_eq_of_l_mem_maximalIdeal hϖ hl hl0 n hn
  rw [h, IsDiscreteValuationRing.addVal_zero] at h2
  exact ENat.top_ne_coe _ h2
end Formalism.MainNotions.N.FrobeniusPowerSeries
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (B y : ℕ) (hB : 1 ≤ B) (hy : 1 ≤ y) :
    cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y) ≠ ⊤ ∧
    ((cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y)).toNat : ℝ) ≤
      eO (O := O) l * max 0 ((y : ℝ) - B / l + 2 + Real.logb l y) := by
  have hp : l.Prime := Fact.out
  have hlp : 0 < l := hp.pos
  set I := (Finset.range (y + 1)).image (fun j => l * j) with hI
  set uu : ℕ → O⟦X⟧ := fun i => P.u ^ (i / l) * P.eps ^ (y - i / l) with huu
  set cc : ℕ → O := fun i => (y.choose (i / l) : O) * (l : O) ^ (y - i / l) with hcc
  have hexp : P.p 1 ^ y = ∑ i ∈ I, uu i * C (cc i) * X ^ i := by
    rw [hI, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hlp h), P.first_partial_unit_eq_exp,
      add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [huu, hcc, Nat.mul_div_cancel_left j hlp, map_mul, map_pow, map_natCast]
    ring
  have hu : ∀ i ∈ I, IsUnit (uu i) := fun i _ => (P.hu.pow _).mul (P.isUnit_eps.pow _)
  have hc : ∀ i ∈ I, cc i ≠ 0 := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    have hjy : j ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hcc, Nat.mul_div_cancel_left j hlp]
    exact mul_ne_zero (natCast_ne_zero_of_l_mem_maximalIdeal hϖ P.hl P.hl0 _ (Nat.choose_pos hjy).ne') (pow_ne_zero _ P.hl0)
  have hX : IsDist (X : O⟦X⟧) := by
    show (X : O⟦X⟧).map (IsLocalRing.residue O) ≠ 0
    rw [map_X]
    exact X_ne_zero
  have hwX : 1 ≤ wdeg (X : O⟦X⟧) := by
    unfold wdeg
    rw [map_X, order_X]
    simp
  have hcont := Mprime_cont hϖ hX hwX I uu hu cc hc B
  rw [← hexp] at hcont
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = min y ((B - 1) / l) := ⟨_, rfl⟩
  have hj0y : j0 ≤ y := hj0 ▸ min_le_left _ _
  have hj0B : j0 ≤ (B - 1) / l := hj0 ▸ min_le_right _ _
  have hlj : l * j0 < B := by
    have h1 := Nat.mul_le_mul_left l hj0B
    have h2 := Nat.mul_div_le (B - 1) l
    omega
  have hmem : l * j0 ∈ I.filter (fun x => x < B) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_image.2 ⟨j0, Finset.mem_range.2 (Nat.lt_succ_of_le hj0y), rfl⟩, hlj⟩
  set v := padicValNat l (y.choose j0) with hv
  have hval : IsDiscreteValuationRing.addVal O (cc (l * j0)) =
      ((eO (O := O) l * (v + (y - j0)) : ℕ) : ℕ∞) := by
    simp only [hcc, Nat.mul_div_cancel_left j0 hlp]
    rw [IsDiscreteValuationRing.addVal_mul, addVal_natCast_eq_of_l_mem_maximalIdeal hϖ P.hl P.hl0 _ (Nat.choose_pos hj0y).ne',
      IsDiscreteValuationRing.addVal_pow, addVal_l_eq_eO hϖ P.hl0, ← hv, nsmul_eq_mul]
    norm_cast
    ring
  have hle : cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y) ≤
      ((eO (O := O) l * (v + (y - j0)) : ℕ) : ℕ∞) := by
    rw [hcont, ← hval]
    exact iInf₂_le (l * j0) hmem
  have hne : cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) hle
  refine ⟨hne, ?_⟩
  have htn : (cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y)).toNat ≤ eO (O := O) l * (v + (y - j0)) := by
    have h := ENat.toNat_le_toNat hle (ENat.coe_ne_top _)
    rwa [ENat.toNat_coe] at h
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hlp
  have hbound : ((v + (y - j0) : ℕ) : ℝ) ≤ max 0 ((y : ℝ) - B / l + 2 + Real.logb l y) := by
    have hcase : j0 = y ∨ j0 = (B - 1) / l := by
      rw [hj0]
      exact min_choice _ _
    rcases hcase with h | h
    · have hv0 : v = 0 := by
        rw [hv, h, Nat.choose_self, padicValNat.one]
      rw [hv0, h, Nat.sub_self]
      simp
    · refine le_trans ?_ (le_max_right _ _)
      have hlog : (v : ℝ) ≤ Real.logb l y := by
        have h1 : v ≤ Nat.log l y := by
          rw [hv, ← Nat.factorization_def _ hp]
          exact Nat.factorization_choose_le_log
        exact le_trans (by exact_mod_cast h1) (Real.natLog_le_logb y l)
      have hBl : (B : ℝ) / l ≤ j0 + 1 := by
        have h1 := Nat.lt_mul_div_succ (B - 1) hlp
        rw [← h] at h1
        have h2 : B ≤ l * (j0 + 1) := by
          generalize l * (j0 + 1) = t at h1
          omega
        have h3 : (B : ℝ) ≤ l * (j0 + 1) := by exact_mod_cast h2
        rw [div_le_iff₀ hlpos]
        linarith
      push_cast [hj0y]
      linarith
  calc ((cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y)).toNat : ℝ)
      ≤ ((eO (O := O) l * (v + (y - j0)) : ℕ) : ℝ) := by exact_mod_cast htn
    _ ≤ eO (O := O) l * max 0 ((y : ℝ) - B / l + 2 + Real.logb l y) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
