-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.Vac.fac_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:54:18.141489+00:00
-- url     : https://prove2.me/submissions/fc001857-2517-4cd8-b508-2fd656398a53

import Definitions.hex_4c.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacA
import Definitions.hex_2d.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
import Theorems.hex_6c.hex_be.Thm_PositivityTheory_Rg_Sw_Glob_Vac_detpm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.Vac
theorem _root_.solution (c s : ℝ) (b : Matrix (Fin n) (Fin n) ℂ) :
    (Real.pi : ℂ) ^ n / ((c : ℂ) • 1 - (Complex.I * ((c * s : ℝ) : ℂ)) • b).det =
      ((Real.pi : ℂ) ^ n / (c : ℂ) ^ n) * ((1 - (Complex.I * (s : ℂ)) • b).det)⁻¹ := by
  rw [detpm, det_smul, Fintype.card_fin, div_mul_eq_div_div, div_eq_mul_inv]
end PositivityTheory.Rg.Sw.Glob.Vac
