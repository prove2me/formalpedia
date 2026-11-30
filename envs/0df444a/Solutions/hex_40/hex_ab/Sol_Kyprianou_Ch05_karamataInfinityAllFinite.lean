-- Prove2me | solution 1 for Kyprianou.Ch05.karamataInfinityAllFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:32:55.295956+00:00
-- url     : https://prove2.me/submissions/62ec71d2-e9dc-4269-91fb-34102675a81f

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch05_positiveLaplaceAntitoneSupported
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- A positive limit excludes infinite transforms arbitrarily near zero. -/
theorem solution (U : Measure Real) (L : Real → Real) (rho : Real)
    (hs : U (Iio 0) = 0)
    (h : Tendsto (fun theta : Real => (positiveLaplace U theta).toReal /
      (theta^(-rho)*L (1/theta))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1)) :
    ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤ := by
  intro t ht
  have hpos := h.eventually (Ioi_mem_nhds (show (0 : Real) < 1 by norm_num))
  have hlt : ∀ᶠ theta : Real in nhdsWithin (0 : Real) (Ioi 0), theta < t :=
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨theta,hθ,hθt⟩ := (hpos.and hlt).exists
  have hf : positiveLaplace U theta ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top, zero_div] at hθ
    exact (lt_irrefl 0) hθ
  exact ne_top_of_le_ne_top hf (positiveLaplaceAntitoneSupported U hs hθt.le)
