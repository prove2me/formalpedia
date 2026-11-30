-- Prove2me | solution 1 for GlobalTheory.VolHeckeCheck.not_hasInfExp_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:26.453444+00:00
-- url     : https://prove2.me/submissions/8c9c5ec9-a4c9-4cf5-8171-4f7f8b7f5e28

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCheck
theorem _root_.solution (D : D7) (χ : (AE D)ˣ →* Circle) (τ : D.what₂.Tau) : ¬ HasInfExp D χ τ (1 / 3) := by
  rintro ⟨n, hn, -⟩
  have h3 : (3 * n : ℚ) = 2 := by rw [hn]; norm_num
  have h4 : 3 * n = 2 := by exact_mod_cast h3
  omega
end GlobalTheory.VolHeckeCheck
