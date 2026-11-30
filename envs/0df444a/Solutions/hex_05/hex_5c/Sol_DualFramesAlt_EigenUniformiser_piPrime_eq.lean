-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.piPrime_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:45.279112+00:00
-- url     : https://prove2.me/submissions/34217e27-883d-4785-bbdb-bac6693a6ea8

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
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (D : Data O Δ) :
    ∃ v' : PowerSeries O, IsUnit v' ∧ piPrime D = X ^ Fintype.card Δ * v' ∧
      constantCoeff v' = ∏ δ, (D.ω δ : O) := by
  refine ⟨∏ δ, D.v δ, ?_, ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff, map_prod]
    simp_rw [D.hv0]
    rw [← Units.coe_prod]
    exact Units.isUnit _
  · unfold piPrime
    simp_rw [D.hv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · rw [map_prod]
    simp_rw [D.hv0]
end DualFramesAlt.EigenUniformiser
