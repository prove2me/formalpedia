-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.wd_memLp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:44:40.390449+00:00
-- url     : https://prove2.me/submissions/810211d2-77e5-4791-8bc4-a755e8aa2cc2

import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_a5.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ClassTwoEntries
import Definitions.hex_da.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroDecay
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
import Definitions.hex_29.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedA
import Theorems.hex_78.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_wd_hs_cont
import Theorems.hex_d0.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_wd_norm_sq
import Theorems.hex_1d.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_wd_exp_hh
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_33.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_umatA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (i : Fin n) {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hc : Continuous (fun g : Formalism.REAL.UJ ε => f (Formalism.MainNotions.S.umat g))) :
    MemLp (wdF ε f) 2 (Formalism.REAL.muG ε) ↔
      Integrable (fun g => Real.exp (2 * (1 / 2 : ℝ) * Formalism.REAL.hh (Formalism.REAL.toM g)) * ‖f (Formalism.REAL.toM g)‖ ^ 2)
        (Formalism.REAL.muG ε) := by
  have hm : AEStronglyMeasurable (wdF ε f) (Formalism.REAL.muG ε) := by
    have : Continuous (wdF ε f) := by
      unfold wdF
      exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (wd_hs_cont.comp (continuous_umatA ε)))).mul hc
    exact this.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have e : (fun g => ‖wdF ε f g‖ ^ 2) =
      fun g => Real.exp (2 * (1 / 2 : ℝ) * Formalism.REAL.hh (Formalism.REAL.toM g)) * ‖f (Formalism.REAL.toM g)‖ ^ 2 := by
    funext g
    rw [wd_norm_sq, wd_exp_hh i]
  rw [e]
end ReciprocityTheory.ChartRestriction.DS
