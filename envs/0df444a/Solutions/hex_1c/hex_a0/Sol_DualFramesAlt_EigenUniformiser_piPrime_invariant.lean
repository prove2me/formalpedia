-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.piPrime_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:25.327987+00:00
-- url     : https://prove2.me/submissions/944c9d93-8f7b-4755-99f0-7863b43dc542

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_63.hex_02.Thm_DualFramesAlt_EigenUniformiser_rho_rho_X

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
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (δ : Δ) : D.ρ δ (piPrime D) = piPrime D := by
  unfold piPrime
  rw [map_prod]
  simp_rw [rho_rho_X]
  exact Equiv.prod_comp (Equiv.mulLeft δ) (fun ε => D.ρ ε X)
end DualFramesAlt.EigenUniformiser
