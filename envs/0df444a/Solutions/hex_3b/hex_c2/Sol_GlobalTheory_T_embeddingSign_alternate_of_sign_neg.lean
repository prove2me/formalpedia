-- Prove2me | solution 1 for GlobalTheory.T.embeddingSign_alternate_of_sign_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:56:25.240535+00:00
-- url     : https://prove2.me/submissions/7ab540dc-8b8a-435d-8d9a-bf4d494f2234

import Mathlib
import Definitions.hex_bf.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingSignAlternateOfSignNeg
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_71.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingSignAlternateOfSignNegStatement
import Theorems.hex_65.hex_ec.Thm_GlobalTheory_signs_alternate_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {fr : Formalism.HC.Frame} (ε : ℤˣ) (τ φ : fr.GG), φ.1.2 = -1 → Alternates (fun i : ZMod (orderOf φ) => pos ε (letter τ φ i)) ∧ Alternates (fun i : ZMod (orderOf φ) => !pos ε (letter τ φ i)) := by
  first | exact @GlobalTheory.signs_alternate_inert | exact GlobalTheory.signs_alternate_inert | (intros; apply GlobalTheory.signs_alternate_inert <;> assumption)
end _root_.GlobalTheory.T
