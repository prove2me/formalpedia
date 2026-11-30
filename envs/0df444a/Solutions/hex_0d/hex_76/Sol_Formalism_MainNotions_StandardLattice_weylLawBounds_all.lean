-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylLawBounds_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:42:28.647921+00:00
-- url     : https://prove2.me/submissions/5505b0bc-9d44-4ce9-a21e-86baaa2d955b

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_7b.hex_55.Thm_Formalism_MainNotions_StandardLattice_weylLawVariation_holds
import Theorems.hex_51.hex_32.Thm_Formalism_MainNotions_StandardLattice_weylLaw_mono_const
import Theorems.hex_0a.hex_28.Thm_Formalism_MainNotions_StandardLattice_thick_places_corollary_of_any_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 C5 : ℝ) (h5 : Conclusion5 D sc C0 C5) (hmk : 0 < massI D D.R.k) :
    Conclusion5₂ D sc C0 (max (C5 + 1) 16) :=
  ⟨weylLaw_mono_const D sc C0 C5 _ (le_trans (by linarith) (le_max_left _ _)) h5,
    thick_places_corollary_of_any_translate D sc C0 C5 _ h5 (le_max_left _ _) (le_trans (by norm_num) (le_max_right _ _)) hmk,
    weylLawVariation_holds D sc C0 _ (le_max_right _ _)⟩
end Formalism.MainNotions.StandardLattice
