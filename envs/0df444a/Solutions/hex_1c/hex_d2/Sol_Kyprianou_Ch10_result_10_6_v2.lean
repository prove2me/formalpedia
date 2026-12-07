-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_6_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:10:49.567439+00:00
-- url     : https://prove2.me/submissions/b6065a70-1f74-4cb2-9174-85a5dfa08c21

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_e2.hex_29.Thm_Kyprianou_Ch10_Grey_grey_actual_extinction_probability_formula
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1) := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T hM hC hY hk hg hG
  obtain ⟨r,_,hroot,_⟩ := largest_mechanism_root_exists_and_tail_positive T hk hg
  have hI := positive_root_iff_supercritical T hk hg
  rw [hroot,ENNReal.coe_pos] at hI
  have hr (x : Time) (hx : 0 < x) :
      extinctionProbability Y x < 1 ↔ 0 < r := by
    rw [grey_actual_extinction_probability_formula Y T hM hC hY hk hg hG x,hroot,
      Immigration.expNegExtended,
      if_neg (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
      ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal]
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one,Real.exp_lt_one_iff,
      neg_lt_zero, mul_pos_iff_of_pos_right (by exact_mod_cast hx), ← NNReal.coe_pos]
  exact ⟨⟨fun ⟨x,hx,h⟩ => hI.mp ((hr x hx).mp h),
    fun h => ⟨1,zero_lt_one,(hr 1 zero_lt_one).mpr (hI.mpr h)⟩⟩,
    fun h x hx => (hr x hx).mpr (hI.mpr h)⟩
