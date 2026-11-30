-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.measurable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:04:08.311331+00:00
-- url     : https://prove2.me/submissions/78792772-4717-4085-ac7b-e116f0fdc13c

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
import Theorems.hex_97.hex_ad.Thm_GlobalTheory_GaussMean_Trunc_continuous_prodFun
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_GaussMean_Density_continuous_qEps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include hc
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (s : Bool) (t : ℝ) : Measurable fun y : Fin n → ℂ =>
    prodFun g y * (Set.Ioi (0 : ℝ)).indicator g (sgn ℝ s * (t - qEps ε y)) :=
  (continuous_prodFun hc n).measurable.mul ((hc.measurable.indicator measurableSet_Ioi).comp
    (measurable_const.mul (measurable_const.sub (continuous_qEps ε).measurable)))
end GlobalTheory.GaussMean.Trunc
