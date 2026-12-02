-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.bound_of_norm_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:34.665445+00:00
-- url     : https://prove2.me/submissions/ad7a7c00-6c97-462d-9c17-a3fc8d842cfe

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_f4.hex_0b.Thm_Formalism_MainNotions_EmbeddingTypes_shaBound_of_globalIndex_of_colength_of_lift
import Theorems.hex_a7.hex_e6.Thm_Formalism_MainNotions_EmbeddingTypes_jump_and_length_of_admitted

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
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
variable {D : D7}
variable (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Decl D i)
variable {ep : Bool}
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
    (hA : admitted i r ρ π dc ep e' c0 cB)
    (hN5 : LargeLevelLemmas.GlobalIndexTheoremPlaces i r ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') cB)
    (hTB : TruncatedSeriesCountingIdentities.admTB i r π cB) : aux₃ i r ρ π dc ep e' c0 cB := by
  intro hL hD hπ
  obtain ⟨hJ, hRow⟩ := jump_and_length_of_admitted i r ρ π dc e' c0 cB hA hL hD hπ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hLC, -⟩ := hA
  exact ⟨hJ, hRow, shaBound_of_globalIndex_of_colength_of_lift i r ρ π dc e' c0 cB hL hD hπ hN5 hTB hJ hRow hLC⟩
end Formalism.MainNotions.EmbeddingTypes
