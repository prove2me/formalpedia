-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Inhab.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:40:45.877476+00:00
-- url     : https://prove2.me/submissions/744ab9b5-cd78-4aec-9a3b-81cad696c0cc

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Theorems.hex_ef.hex_37.Thm_GlobalTheory_Diag_PG_Inhab_exists_hc
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
namespace GlobalTheory.Diag.PG.Inhab
theorem _root_.solution (R : Ranks) (Del h : ℕ) (x a b b' S M : ℝ) (hD : 1 ≤ Del) (hh : R.t + 3 ≤ 2 * h) (hx : 1 ≤ x)
    (hS : S * S = b) (hM : 10 ≤ M) (hMS : M * M ≤ S) (hSb : S ≤ b' / x) (hba' : b' ≤ a) (hba : b ≤ a) (haM : a ≤ M * b)
    (hkD : 4 * (R.k : ℝ) * Del ≤ M) (heta : 2 * (R.m : ℝ) * h ≤ M) (p : Prop) :
    ∃ P : HCParam R, (∀ i, P.v i = ((R.k - 2 - i.1 : ℕ) : ℚ) * (4 * Del)) ∧
      (∀ (l : ℕ) (hl : l < R.k - 2), P.u ⟨l + 1, by omega⟩ = P.v ⟨l, by omega⟩ - 1 / 2) ∧
      (∀ (j : ℕ) (hj : j + 1 < R.m), P.b ⟨j + 1, hj⟩ - P.b ⟨j, by omega⟩ = 2 * h) ∧
      (∀ j, S ≤ (P.b j : ℝ) ∧ (P.b j : ℝ) ≤ b ^ 2) ∧
      (∀ h0 h1, (P.b ⟨R.m - 1, h1⟩ : ℝ) ≤ 2 * (P.b ⟨0, h0⟩ : ℝ)) ∧
      (p → ∀ k0 k1 m0, ((P.u ⟨0, k0⟩ : ℝ) = (⌈a⌉ : ℝ) + ((R.k : ℝ) - 1) / 2 ∧
          (P.u ⟨R.k - 1, k1⟩ : ℝ) = -(⌈b'⌉ : ℝ) - ((R.k : ℝ) - 1) / 2 ∧
          (P.b ⟨0, m0⟩ : ℝ) = (⌈b'⌉ : ℝ) + (⌊b' / x⌋ : ℝ) ∧
          ∀ j, (P.e j : ℝ) ≤ (⌈b'⌉ : ℝ) + b' / x + 2 * (R.m : ℝ) * h) ∧
        S ≤ (P.u ⟨0, k0⟩ : ℝ) ∧ (P.u ⟨0, k0⟩ : ℝ) ≤ b ^ 2 ∧ 3 ≤ (P.b ⟨0, m0⟩ : ℝ) + (P.u ⟨R.k - 1, k1⟩ : ℝ) ∧
          (P.b ⟨0, m0⟩ : ℝ) / 2 ≤ -(P.u ⟨R.k - 1, k1⟩ : ℝ)) ∧
      (¬ p → (∀ k0, P.u ⟨0, k0⟩ = ((R.k - 2 : ℕ) : ℚ) * (4 * Del) + 4 * R.k * Del + 1 / 2) ∧
        (∀ k1, P.u ⟨R.k - 1, k1⟩ = -1 / 2) ∧ ∀ j, b ≤ (P.b j : ℝ) ∧ (P.e j : ℝ) ≤ b + 2 * (R.m : ℝ) * h + 1) := by
  obtain ⟨k', hk'⟩ := R.k_even
  have hk2 : (R.k : ℝ) = 2 * k' := by rw [hk']; push_cast; ring
  have hk3 : 3 ≤ R.k := by have := R.m_add_three_le_k; omega
  have hk0 : (1 : ℝ) ≤ k' := by exact_mod_cast (by omega : 1 ≤ k')
  have hD' : (1 : ℝ) ≤ Del := by exact_mod_cast hD
  have hkM : (R.k : ℝ) ≤ M := by nlinarith
  have hM2 : 10 * M ≤ S := by nlinarith
  have hSb0 : 10 * S ≤ b := by nlinarith
  have hbb : 10 * (M * b) ≤ b ^ 2 := by nlinarith
  have hMb : 10 * b ≤ M * b := by nlinarith
  have hq : b' / x ≤ b' := div_le_self (by
    have h1 : 0 ≤ b' / x := by linarith
    have h2 : b' = b' / x * x := by field_simp
    rw [h2]; positivity) hx
  have c1 := Int.le_ceil a
  have c2 := Int.ceil_lt_add_one a
  have c3 := Int.le_ceil b
  have c4 := Int.ceil_lt_add_one b
  have c5 := Int.le_ceil b'
  have c6 := Int.ceil_lt_add_one b'
  have c7 := Int.floor_le (b' / x)
  have c8 := Int.lt_floor_add_one (b' / x)
  have hj : ∀ j : Fin R.m, 0 ≤ 2 * (h : ℝ) * (j.1 : ℝ) ∧ 2 * (h : ℝ) * (j.1 : ℝ) + h ≤ 2 * (R.m : ℝ) * h := fun j => by
    have : (j.1 : ℝ) + 1 ≤ R.m := by exact_mod_cast j.2
    have : (0 : ℝ) ≤ h := by positivity
    exact ⟨by positivity, by nlinarith⟩
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hk4 : ((R.k - 2 : ℕ) : ℝ) * (4 * Del) ≤ M := by
    have : ((R.k - 2 : ℕ) : ℝ) ≤ R.k := by exact_mod_cast Nat.sub_le _ _
    nlinarith
  have common : ∀ (B : ℤ) (P : HCParam R), S ≤ B → (B : ℝ) + M ≤ b ^ 2 → (∀ j, P.b j = B + 2 * h * j.1) →
      (∀ (j : ℕ) (hj : j + 1 < R.m), P.b ⟨j + 1, hj⟩ - P.b ⟨j, by omega⟩ = 2 * h) ∧
      (∀ j, S ≤ (P.b j : ℝ) ∧ (P.b j : ℝ) ≤ b ^ 2) ∧
      (∀ h0 h1, (P.b ⟨R.m - 1, h1⟩ : ℝ) ≤ 2 * (P.b ⟨0, h0⟩ : ℝ)) := by
    intro B P B1 B2 hb
    refine ⟨fun j _ => by rw [hb, hb]; push_cast; ring, fun j => ?_, fun h0 h1 => ?_⟩
    · have := hj j
      rw [hb]; push_cast; constructor <;> linarith
    · have := hj ⟨R.m - 1, h1⟩
      rw [hb, hb]; push_cast at this ⊢; linarith
  by_cases hp : p
  · obtain ⟨P, hv, u0, u1, hl, hb, he⟩ := exists_hc R Del h (⌈a⌉ + k' - 1) (-⌈b'⌉ - k' + 1) (⌈b'⌉ + ⌊b' / x⌋) hD hh
      (by rw [← Int.cast_le (R := ℝ)]; push_cast; linarith)
      (by rw [← Int.cast_le (R := ℝ)]; push_cast; linarith)
      (by rw [← Int.cast_le (R := ℝ)]; push_cast; linarith)
    obtain ⟨d1, d2, d3⟩ := common _ P (by push_cast; linarith) (by push_cast; linarith) hb
    refine ⟨P, hv, hl, d1, d2, d3, fun _ k0 k1 m0 => ?_, fun h => absurd hp h⟩
    rw [u0, u1, hb]
    push_cast
    refine ⟨⟨by linarith, by linarith, by ring, fun j => ?_⟩, by linarith, by linarith, by linarith, by linarith⟩
    have := hj j
    rw [he]; push_cast; linarith
  · obtain ⟨P, hv, u0, u1, hl, hb, he⟩ := exists_hc R Del h (((R.k - 2 : ℕ) : ℤ) * (4 * Del) + 4 * R.k * Del) 0 ⌈b⌉ hD hh
      (le_add_of_nonneg_right (by positivity)) le_rfl
      (by rw [← Int.cast_le (R := ℝ)]; push_cast; linarith)
    obtain ⟨d1, d2, d3⟩ := common _ P (by linarith) (by linarith) hb
    refine ⟨P, hv, hl, d1, d2, d3, fun h => absurd h hp, fun _ => ⟨fun k0 => ?_, fun k1 => ?_, fun j => ?_⟩⟩
    · rw [u0]; push_cast; ring
    · rw [u1]; norm_num
    · have := hj j
      rw [hb, he]; push_cast; constructor <;> linarith
end GlobalTheory.Diag.PG.Inhab
