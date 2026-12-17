-- Prove2me | solution 1 for GlobalTheory.T.arithmetic_mixed_volume_parameter_max_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:59.702708+00:00
-- url     : https://prove2.me/submissions/81e7da20-0538-4ae9-95fe-5bcb73982d27

import Mathlib
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwoStatement
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_14.hex_c5.Thm_GlobalTheory_ShFam_ParamTwo_arMix_eq_max_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D), O.Core → ∀ (Sx : Finset ℕ) (R : ℝ) (p : ℕ), O.Y.arMix Sx R p = O.Y.arMix Sx (max R 2) p := by
  first | exact @GlobalTheory.ShFam.ParamTwo.arMix_eq_max_two | exact GlobalTheory.ShFam.ParamTwo.arMix_eq_max_two | (intros; apply GlobalTheory.ShFam.ParamTwo.arMix_eq_max_two <;> assumption)
end _root_.GlobalTheory.T
