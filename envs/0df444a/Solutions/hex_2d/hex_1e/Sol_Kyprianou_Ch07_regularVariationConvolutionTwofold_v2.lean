-- Prove2me | solution 1 for Kyprianou.Ch07.regularVariationConvolutionTwofold_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T12:44:19.459439+00:00
-- url     : https://prove2.me/submissions/9222e609-202a-4e14-952f-c0c0e652d57a

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_48.hex_d8.Thm_Kyprianou_Ch07_regularVariationConvolutionTwofoldLiminf
import Theorems.hex_49.hex_80.Thm_Kyprianou_Ch07_regularVariationConvolutionTwofoldLimsup
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (PiH : Measure Real) (alpha : Real)
    (hAlpha : 0 < alpha)
    (hPositiveJumpSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hLargeFinite : PiH (Set.Ioi (1 : Real)) < ⊤)
    (hLargePositive : 0 < PiH (Set.Ioi (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha)) :
    let nu : Measure Real := Kyprianou.Ch07.largeJumpNormalisedLaw PiH;
      Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower nu 2) (Set.Ioi x)).toReal /
          (((2 : Nat) : Real) * (nu (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)) := by
  intro nu
  show Tendsto (fun x : Real =>
      ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) 2) (Set.Ioi x)).toReal /
        (((2 : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal))
    atTop (nhds (1 : Real))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hliminf := Kyprianou.Ch07.regularVariationConvolutionTwofoldLiminf
    PiH alpha hAlpha hPositiveJumpSupport hLargeFinite hLargePositive hRegular (ε / 2) (half_pos hε)
  have hlimsup := Kyprianou.Ch07.regularVariationConvolutionTwofoldLimsup
    PiH alpha hAlpha hPositiveJumpSupport hLargeFinite hLargePositive hRegular (ε / 2) (half_pos hε)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hliminf
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hlimsup
  refine ⟨max N1 N2, fun x hx => ?_⟩
  have hxlo := hN1 x (le_trans (le_max_left _ _) hx)
  have hxhi := hN2 x (le_trans (le_max_right _ _) hx)
  rw [Real.dist_eq]
  have habs : |((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) 2) (Set.Ioi x)).toReal /
        (((2 : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) - 1| ≤ ε / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact lt_of_le_of_lt habs (half_lt_self hε)
