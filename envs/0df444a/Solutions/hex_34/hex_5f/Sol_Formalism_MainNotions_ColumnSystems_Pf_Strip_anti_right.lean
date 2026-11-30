-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Strip.anti_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:43:37.22432+00:00
-- url     : https://prove2.me/submissions/abfa8113-e82a-40c2-8c39-f35e049a0ef5

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Theorems.hex_ae.hex_40.Thm_Formalism_MainNotions_ColumnSystems_Pf_antitone_of_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Strip
theorem _root_.solution {r : ℕ} {nu mu : Fin r → ℤ} {g : ℕ} (h : Strip nu mu g) : Antitone mu :=
  antitone_of_adj fun i j hij => (h.1 j).trans (h.2.1 i j hij)
end Strip
end Formalism.MainNotions.ColumnSystems.Pf
