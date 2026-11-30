-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.rho_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:27.339616+00:00
-- url     : https://prove2.me/submissions/8fa587d9-ca5b-4246-b3df-2af60534daf0

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_fb.hex_7f.Thm_DualFramesAlt_EigenUniformiser_constantCoeff_rho_X
import Theorems.hex_dc.hex_d0.Thm_DualFramesAlt_EigenUniformiser_algHom_subst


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
theorem _root_.solution (δ : Δ) {p : PowerSeries O} (hp : constantCoeff p = 0) (g : PowerSeries O) :
    D.ρ δ (PowerSeries.subst p g) = PowerSeries.subst (D.ρ δ p) g :=
  algHom_subst (D.ρ δ).toAlgHom (constantCoeff_rho_X D δ) hp g
end DualFramesAlt.EigenUniformiser
