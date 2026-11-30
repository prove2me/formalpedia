-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_pre_of_gens_736abc4c6c6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:15.015323+00:00
-- url     : https://prove2.me/submissions/6c1f5235-4000-4420-88b8-b9255a0f0c45

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
import Theorems.hex_fe.hex_ba.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ser_zero_b515e179265a
import Theorems.hex_f0.hex_0d.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ser_add_70dce313192d
import Theorems.hex_63.hex_7c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ser_mul_e62248fdee7f
import Theorems.hex_20.hex_1f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries Finset
variable {B : Type} [CommRing B]
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (B ι : Type) [CommRing B] (x : ι → B) (g : ι → ℕ → B) (h0 : ∀ i, g i 0 = 1)
    (h1 : ∀ i, g i 1 = x i) (hm : ∀ i n, n ≠ 0 → g i n ∈ Ideal.span (Set.range x))
    (hmul : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n))
    (hrel : ∀ c : ι →₀ B, (c.sum fun i a ↦ a * x i) = 0 →
      (c.prod fun i a ↦ PowerSeries.mk fun n ↦ a ^ n * g i n) = 1) :
    ∃ γ : ℕ → B → B, IsPreDP (Ideal.span (Set.range x)) γ ∧ ∀ i n, γ n (x i) = g i n := by
  classical
  let Φ : (ι →₀ B) → B⟦X⟧ := fun c ↦ c.prod fun i a ↦ ser (g i) a
  let l : (ι →₀ B) →ₗ[B] B := Finsupp.linearCombination B x
  have hl : ∀ c, l c = c.sum fun i a ↦ a * x i := fun c ↦ rfl
  have Φadd : ∀ c c', Φ (c + c') = Φ c * Φ c' := fun c c' ↦
    Finsupp.prod_add_index' (fun i ↦ ser_zero (h0 i)) fun i ↦ ser_add (hmul i)
  have Φ0 : Φ 0 = 1 := Finsupp.prod_zero_index
  have Φs : ∀ i a, Φ (Finsupp.single i a) = ser (g i) a := fun i a ↦
    Finsupp.prod_single_index (ser_zero (h0 i))
  have Φwd : ∀ c c', l c = l c' → Φ c = Φ c' := fun c c' h ↦ by
    have : Φ (c - c') = 1 := hrel _ (by rw [← hl, map_sub, h, sub_self])
    rw [← sub_add_cancel c c', Φadd, this, one_mul]
  have hJ : ∀ y, y ∈ Ideal.span (Set.range x) ↔ ∃ c, l c = y := fun y ↦
    Finsupp.mem_span_range_iff_exists_finsupp
  have Φsm : ∀ a c, Φ (a • c) = rescale a (Φ c) := fun a c ↦ by
    induction c using Finsupp.induction_linear with
    | zero => rw [smul_zero, Φ0, map_one]
    | add c c' h h' => rw [smul_add, Φadd, Φadd, h, h', map_mul]
    | single i b => rw [Finsupp.smul_single, Φs, Φs, smul_eq_mul, ser_mul]
  have key : ∀ c, coeff 0 (Φ c) = 1 ∧ coeff 1 (Φ c) = l c ∧
      (∀ n, n ≠ 0 → coeff n (Φ c) ∈ Ideal.span (Set.range x)) ∧ IsExp (Φ c) := fun c ↦ by
    induction c using Finsupp.induction_linear with
    | zero =>
      rw [Φ0]
      refine ⟨by simp, by simp, fun n hn ↦ by simp [coeff_one, hn], fun m n ↦ ?_⟩
      rcases m with _ | m <;> rcases n with _ | n <;> simp [coeff_one]
    | add c c' h h' =>
      rw [Φadd]
      refine ⟨by rw [coeff_mul]; simp [h.1, h'.1, -coeff_zero_eq_constantCoeff], ?_, fun n hn ↦ ?_,
        h.2.2.2.mul h'.2.2.2⟩
      · rw [coeff_mul, Finset.Nat.antidiagonal_succ]
        simp [h.1, h'.1, h.2.1, h'.2.1, -coeff_zero_eq_constantCoeff, add_comm]
      · rw [coeff_mul]
        refine Ideal.sum_mem _ fun p hp ↦ ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        by_cases h1 : p.1 = 0
        · exact Ideal.mul_mem_left _ _ (h'.2.2.1 _ (by omega))
        · exact Ideal.mul_mem_right _ _ (h.2.2.1 _ h1)
    | single i b =>
      rw [Φs]
      refine ⟨by simp [ser, h0], by simp [ser, h1, l], fun n hn ↦ ?_, fun m n ↦ ?_⟩
      · rw [ser, coeff_mk]; exact Ideal.mul_mem_left _ _ (hm i n hn)
      · simp only [ser, coeff_mk, pow_add]
        linear_combination (b ^ m * b ^ n) * hmul i m n
  let γ : ℕ → B → B := fun n y ↦ if h : ∃ c, l c = y then coeff n (Φ h.choose) else 0
  have hγ : ∀ n c, γ n (l c) = coeff n (Φ c) := fun n c ↦ by
    have h : ∃ c', l c' = l c := ⟨c, rfl⟩
    simp only [γ, dif_pos h, Φwd _ _ h.choose_spec]
  refine ⟨γ, ⟨fun n y hy ↦ dif_neg fun h ↦ hy ((hJ y).2 h), ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i n ↦ ?_⟩
  · intro y hy
    obtain ⟨c, rfl⟩ := (hJ y).1 hy
    rw [hγ, (key c).1]
  · intro y hy
    obtain ⟨c, rfl⟩ := (hJ y).1 hy
    rw [hγ, (key c).2.1]
  · intro n hn y hy
    obtain ⟨c, rfl⟩ := (hJ y).1 hy
    rw [hγ]; exact (key c).2.2.1 n hn
  · intro n y hy z hz
    obtain ⟨c, rfl⟩ := (hJ y).1 hy
    obtain ⟨c', rfl⟩ := (hJ z).1 hz
    simp only [← map_add, hγ, Φadd, coeff_mul]
  · intro n a y hy
    obtain ⟨c, rfl⟩ := (hJ y).1 hy
    rw [← smul_eq_mul, ← map_smul, hγ, hγ, Φsm, coeff_rescale]
  · intro m n y hy
    obtain ⟨c, rfl⟩ := (hJ y).1 hy
    simp only [hγ]
    exact (key c).2.2.2 m n
  · have : x i = l (Finsupp.single i 1) := by simp [l]
    rw [this, hγ, Φs]; simp [ser]
end FubiniStudyChowHeightFormula₂.Adr
