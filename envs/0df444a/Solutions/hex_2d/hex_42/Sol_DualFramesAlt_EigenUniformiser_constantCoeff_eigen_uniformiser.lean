-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.constantCoeff_eigen_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:39:31.803593+00:00
-- url     : https://prove2.me/submissions/a49664cd-ac5c-45c5-afb4-c4bc7a9c24da

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_92.hex_69.Thm_DualFramesAlt_EigenUniformiser_coeff_zero_eigen_uniformiser

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution : constantCoeff (pi1 D hs) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_eigen_uniformiser]
end DualFramesAlt.EigenUniformiser
