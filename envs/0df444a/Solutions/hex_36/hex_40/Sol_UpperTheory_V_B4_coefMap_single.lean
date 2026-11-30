-- Prove2me | solution 1 for UpperTheory.V.B4.coefMap_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:16.439182+00:00
-- url     : https://prove2.me/submissions/04a7dd10-a417-4253-b621-346a09683787

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.B4
open UpperTheory.V.Bern
variable {G Γ : Type} [CommGroup G] [CommGroup Γ]
namespace UpperTheory.V.B4
theorem _root_.solution (R : Type) [CommRing R] (g : Γ) (n : ℤ) :
    coefMap R Γ (MonoidAlgebra.single g n) = MonoidAlgebra.single g (n : R) := by
  simp [coefMap, MonoidAlgebra.smul_single]
end UpperTheory.V.B4
