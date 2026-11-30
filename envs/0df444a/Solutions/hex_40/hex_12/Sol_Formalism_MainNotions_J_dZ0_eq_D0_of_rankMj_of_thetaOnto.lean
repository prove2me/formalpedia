-- Prove2me | solution 1 for Formalism.MainNotions.J.dZ0_eq_D0_of_rankMj_of_thetaOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:50:05.364053+00:00
-- url     : https://prove2.me/submissions/4bf22f1f-c29a-425d-ab5b-dda5ab415de4

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
import Theorems.hex_99.hex_7f.Thm_Formalism_MainNotions_J_finrank_Zj_of_injective
import Theorems.hex_de.hex_c0.Thm_Formalism_MainNotions_J_thetaT_injective_of_onto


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hM : RankMj D) (h : ThetaOnto D D.what₂.mu0) :
    ∀ j ∈ SizeData₂.lifts D, L.dZ0 j = D.what₂.D0 := by
  intro j hj
  unfold SizeData₂.dZ0
  rw [finrank_Zj_of_injective D.what₂ _ j (thetaT_injective_of_onto D.what₂ _ j (h j hj)), hM j hj]
end Formalism.MainNotions.J
