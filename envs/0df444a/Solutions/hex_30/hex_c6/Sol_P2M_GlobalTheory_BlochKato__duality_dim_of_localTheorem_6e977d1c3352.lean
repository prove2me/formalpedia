-- Prove2me | solution 1 for P2M_GlobalTheory_BlochKato__duality_dim_of_localTheorem_6e977d1c3352
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:28:19.238651+00:00
-- url     : https://prove2.me/submissions/fd769992-823f-4c0c-8e61-713ed8d5441a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_7d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualityDimOfLocalTheorem
import Theorems.hex_bc.hex_66.Thm_P2M_GlobalTheory_BlochKato__localTheorem_iff_485dff788f07

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BlochKato₂
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
namespace GlobalTheory.BlochKato₂
theorem _root_.solution : ∀ D : D7, LocalSituation.Conclusion5 D → BlochKatoReduction.Gen.adm3 D ∧ BlochKatoReduction.adm3 D :=
  fun D h => ⟨((localTheorem_iff D).1 h).1, ((localTheorem_iff D).1 h).1⟩
end GlobalTheory.BlochKato₂
