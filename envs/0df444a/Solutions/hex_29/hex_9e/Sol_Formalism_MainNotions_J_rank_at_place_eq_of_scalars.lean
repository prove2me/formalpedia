-- Prove2me | solution 1 for Formalism.MainNotions.J.rank_at_place_eq_of_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:18:50.022621+00:00
-- url     : https://prove2.me/submissions/ff07b875-8765-4b34-a94f-6741940f285b

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
import Theorems.hex_a7.hex_0a.Thm_Formalism_MainNotions_J_theta_injective_of_scalars
import Theorems.hex_99.hex_7f.Thm_Formalism_MainNotions_J_finrank_Zj_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hM : RankMj D) (h42 : Formalism.MainNotions.SumRepresentations.Conclusion42 D)
    (hI : Rows.IsotInternal D.what₂) (i : D.nd.Loc) (hj : D.nd.j i ∈ SizeData₂.lifts D) :
    L.zeroSpaceRankAtPlace (D.nd.j i) (D.nd.w i) = D.what₂.D0 := by
  have h := theta_injective_of_scalars D h42 hI i hj
  unfold SizeData₂.zeroSpaceRankAtPlace
  rw [← D.nd.mu_w i, finrank_Zj_of_injective D.what₂ _ _ h, hM _ hj]
end Formalism.MainNotions.J
