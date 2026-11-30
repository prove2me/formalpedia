-- Prove2me | solution 1 for PI.IsoDetW.Loc.chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:24:18.186133+00:00
-- url     : https://prove2.me/submissions/190ff4c7-cad1-4a1b-8290-cf4048847a8c

import Mathlib
import Definitions.hex_24.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalLat
import Definitions.hex_7d.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalDet
import Theorems.hex_2f.hex_9e.Thm_PI_IsoDetW_Loc_chi_mul
import Theorems.hex_bc.hex_5a.Thm_PI_IsoDetW_Loc_chi_transvection
import Theorems.hex_a3.hex_15.Thm_PI_IsoDetW_Loc_chi_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IsoDetW PI.IsoDetW.Loc
open PI.IsoDetDefs IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "FI" => FractionalIdeal (nonZeroDivisors R) K
namespace PI.IsoDetW.Loc
theorem _root_.solution (P : HeightOneSpectrum R) (g : Matrix ι ι K) (hg : g.det ≠ 0) :
    chi R P g = FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors R) g.det) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => chi R P M = FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors R) M.det))
    g hg ?_ ?_ ?_
  · intro D hD
    have hD' : ∀ i, D i ≠ 0 := by
      intro i hi
      rw [Matrix.det_diagonal] at hD
      exact hD (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    rw [chi_diagonal P D hD', Matrix.det_diagonal]
  · intro t
    rw [Matrix.TransvectionStruct.det, FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    exact chi_transvection P t.hij t.c
  · intro A B hA hB hA' hB'
    rw [chi_mul P hA hB, hA', hB', Matrix.det_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul K P (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hA)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hB)]
end PI.IsoDetW.Loc
