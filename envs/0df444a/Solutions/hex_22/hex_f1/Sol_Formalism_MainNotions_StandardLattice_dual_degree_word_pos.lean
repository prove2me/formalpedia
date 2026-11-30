-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.dual_degree_word_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:20:32.997625+00:00
-- url     : https://prove2.me/submissions/2406cdec-09ae-48d3-af4a-64a25d5033a2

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
import Theorems.hex_fc.hex_83.Thm_Formalism_MainNotions_StandardLattice_dim_weyl_pos_of_strictAnti
import Theorems.hex_c3.hex_64.Thm_Formalism_MainNotions_StandardLattice_column_param_strictAnti
import Theorems.hex_3d.hex_84.Thm_Formalism_MainNotions_StandardLattice_local_indices_pos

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
theorem _root_.solution (D : D7) (hg : ∀ i, 3 ≤ D.host.g i) (hmk : 0 < massI D D.R.k) (u : D.what₂.Word) :
    0 < duStarU D u := by
  unfold duStarU duStarP
  exact mul_pos (mul_pos hmk (local_indices_pos D hg).1)
    (Finset.prod_pos fun ρ _ => dim_weyl_pos_of_strictAnti _ (column_param_strictAnti D u ρ))
end Formalism.MainNotions.StandardLattice
