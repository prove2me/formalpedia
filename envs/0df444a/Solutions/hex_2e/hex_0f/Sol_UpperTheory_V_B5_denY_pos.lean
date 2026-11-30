-- Prove2me | solution 1 for UpperTheory.V.B5.denY_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:27:00.273834+00:00
-- url     : https://prove2.me/submissions/e4544259-290d-4538-9a66-ea47d82bdfb5

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
namespace UpperTheory.V.B5
theorem _root_.solution {N k : ℕ} (hN : 0 < N) (hk : 0 < k) : 0 < denY N k := by
  unfold denY; positivity
end UpperTheory.V.B5
