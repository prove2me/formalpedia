-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPassageAlmostSureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:36:07.772946+00:00
-- url     : https://prove2.me/submissions/e5d4de1f-1a4b-4721-be49-0bf3450e456d

import Theorems.hex_df.hex_4c.Thm_Kyprianou_Ch05_positiveMeanLaplaceStrictV1
import Theorems.hex_92.hex_12.Thm_Kyprianou_Ch05_subordinatorLaplaceNatPowV1
import Theorems.hex_14.hex_3e.Thm_Kyprianou_Ch05_finitePassageGeometricBoundV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Geometric Laplace decay implies almost-sure passage. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (x : Real) :
    ∀ᵐ w ∂P, PassageFinite Y death x w := by
  let g : ENNReal := ∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P
  have hg : g < 1 := positiveMeanLaplaceStrictV1 P Y death hKilled hFiniteMean hPositiveMean
  have hb (n : Nat) (hn : 0 < n) :
      P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ g ^ n := by
    simpa only [g, ← subordinatorLaplaceNatPowV1 P Y death hKilled n] using
      finitePassageGeometricBoundV1 P Y death hKilled x n hn
  have hl := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hg
  have hz : P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hl
      (eventually_atTop.2 ⟨1, fun n hn => hb n (by omega)⟩)
  exact ae_iff.mpr ((mul_eq_zero.mp (le_antisymm hz bot_le)).resolve_right (by positivity))
