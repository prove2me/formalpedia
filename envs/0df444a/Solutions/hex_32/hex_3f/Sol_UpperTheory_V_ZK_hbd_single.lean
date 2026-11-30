-- Prove2me | solution 1 for UpperTheory.V.ZK.hbd_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:32:12.527757+00:00
-- url     : https://prove2.me/submissions/b3887dbf-37b5-4ab5-89d5-caac7802ef6e

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
namespace UpperTheory.V.ZK
theorem _root_.solution (n : ℕ) (x : Fin (n + 1) → G) (c : A) : hbd A G n (Finsupp.single x c) =
    c • ∑ j : Fin (n + 1), ((-1 : A) ^ (j : ℕ)) • Finsupp.single (fun i => x (j.succAbove i)) 1 := by
  simp only [hbd, Finsupp.linearCombination_single]
end UpperTheory.V.ZK
