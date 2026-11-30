-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.local_indices_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:09:38.161387+00:00
-- url     : https://prove2.me/submissions/b5d30ad4-3dea-4564-817d-ab8ed4fa0233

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
import Theorems.hex_c7.hex_cb.Thm_Formalism_MainNotions_StandardLattice_levelRowCard_holds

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
theorem _root_.solution (D : D7) (hg : ∀ i, 3 ≤ D.host.g i) :
    0 < idxPi D (D.host.g 0) (D.host.g 1) ∧ 0 < idxSig D (D.host.g 0) (D.host.g 1) := by
  have h := fun i => levelRowCard_holds D i (hg i)
  have hp : ∀ i, (0 : ℝ) < (D.host.g i : ℝ) := fun i => by exact_mod_cast (D.host.g_prime i).pos
  have c : ∀ i, 0 < idxColLoc (D.host.g i) D.R.k :=
    fun i => lt_of_lt_of_le (div_pos (pow_pos (hp i) _) two_pos) (h i).1
  have r : ∀ i, 0 < idxRowLoc (D.host.g i) D.R.k D.R.m :=
    fun i => lt_of_lt_of_le (div_pos (pow_pos (hp i) _) two_pos) (h i).2.2.1
  exact ⟨mul_pos (pow_pos (c 0) _) (pow_pos (c 1) _), mul_pos (pow_pos (r 0) _) (pow_pos (r 1) _)⟩
end Formalism.MainNotions.StandardLattice
