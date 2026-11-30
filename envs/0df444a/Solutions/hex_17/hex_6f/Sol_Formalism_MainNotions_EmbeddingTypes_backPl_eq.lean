-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.backPl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:11:11.009464+00:00
-- url     : https://prove2.me/submissions/e1ab2cce-4016-4515-b8c7-af17dcded591

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_c0.hex_11.Thm_P2M_Formalism_MainNotions_EmbeddingTypes_conjPl_unique__25badb257639

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {u v : HeightOneSpectrum (𝓞 D.host.E)} (hu : u ∈ dc.col)
    (huv : IsConjPl D.host u v) : backPl i dc v = u := by
  have hex : ∃ u ∈ dc.col, IsConjPl D.host u v := ⟨u, hu, huv⟩
  unfold backPl
  rw [dif_pos hex]
  obtain ⟨_, hc⟩ := hex.choose_spec
  exact conjPl_unique' _ _ _ _ hc huv
end Formalism.MainNotions.EmbeddingTypes
