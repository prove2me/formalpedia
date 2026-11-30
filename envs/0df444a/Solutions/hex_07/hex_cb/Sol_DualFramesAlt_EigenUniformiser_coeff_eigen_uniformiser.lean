-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.coeff_eigen_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:20:20.212864+00:00
-- url     : https://prove2.me/submissions/9fdeed80-80a8-429c-814a-340879fe8aeb

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser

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
theorem _root_.solution (n : ℕ) : coeff n (pi1 D hs) =
    ((hs.unit⁻¹ : Oˣ) : O) * ∑ δ, (((D.ω δ)⁻¹ : Oˣ) : O) * coeff n (D.ρ δ X) := by
  simp [pi1, map_sum, smul_eq_mul]
end DualFramesAlt.EigenUniformiser
