-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T15:10:44.447583+00:00
-- url     : https://prove2.me/submissions/000908d6-83ca-4bb5-b015-1745a218a91d

import Mathlib
import Definitions.hex_bd.hex_86.Def_MoneyBurningTrade_IndependentSurplus_Supplement_JointObjectives
import Definitions.hex_d6.hex_55.Def_MoneyBurningTrade_IndependentSurplus_Supplement_GeometricLaw
import Definitions.hex_45.hex_7e.Def_MoneyBurningTrade_IndependentSurplus_IsDSIC
import Definitions.hex_6e.hex_45.Def_MoneyBurningTrade_IndependentSurplus_IsIR
import Definitions.hex_ae.hex_a2.Def_MoneyBurningTrade_IndependentSurplus_IsWBB

open MeasureTheory

set_option autoImplicit false
open MoneyBurningTrade.IndependentSurplus MoneyBurningTrade.IndependentSurplus.Supplement

theorem solution (n : ℕ) (hn : 4 ≤ n) (T : Set ℝ) (hT0 : T ⊆ Set.Ici 0) (hT : T.OrdConnected)
    (hq0 : geomGrid n 0 ∈ T) (hq1 : (1 : ℝ) ∈ T) (M : SecondBestBT.Mechanism)
    (hM : IsMechanism T M) (hdsic : IsDSIC T M) (hir : IsIR T M) (hwbb : IsWBB T M) :
    SW (geomLaw n) M =
      1 / geomZ n * ∑ i ∈ Finset.Icc 1 n,
        (1 / geomRatio n + (1 - 1 / geomRatio n) * M.x (geomGrid n (i - 1), geomGrid n i)) := by
  have hR : 1 ≤ geomRatio n := by
    unfold geomRatio
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  have hRpos : 0 < geomRatio n := by linarith
  have hq : ∀ i, 0 < geomGrid n i := fun i => zpow_pos hRpos _
  have hprev : ∀ i ∈ Finset.Icc 1 n, geomGrid n (i - 1) = geomGrid n i / geomRatio n := by
    intro i hi
    have h1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    unfold geomGrid
    rw [div_eq_mul_inv, ← zpow_sub_one₀ hRpos.ne']
    congr 1; push_cast [h1]; ring
  have hZ : 0 < geomZ n := by
    unfold geomZ
    apply Finset.sum_pos (fun i _ => by have := hq i; positivity)
    exact ⟨1, by simp; omega⟩
  unfold SW geomLaw
  rw [integral_finsetSum_measure]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
        (by have := hq i; positivity)]
    · unfold welfarePoint
      simp only
      rw [hprev i hi, smul_eq_mul]
      have := hq i
      field_simp
      ring
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
