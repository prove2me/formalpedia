-- Prove2me | solution 1 for GlobalTheory.T.presentation_extension_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:25.764718+00:00
-- url     : https://prove2.me/submissions/56b242c3-d90d-4b50-96d1-30509a405184

import Mathlib
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_89.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosedStatement
import Theorems.hex_6e.hex_7a.Thm_GlobalTheory_FrobFilt_ExtPres_exists_pres_of_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), ∀ S : ShortComplex B.X.Modules, S.ShortExact → (∃ P : Pres B, Nonempty (S.X₁ ≅ P.mod)) → (∃ P : Pres B, Nonempty (S.X₃ ≅ P.mod)) → ∃ P : Pres B, Nonempty (S.X₂ ≅ P.mod) := by
  first | exact @GlobalTheory.FrobFilt.ExtPres.exists_pres_of_shortExact | exact GlobalTheory.FrobFilt.ExtPres.exists_pres_of_shortExact | (intros; apply GlobalTheory.FrobFilt.ExtPres.exists_pres_of_shortExact <;> assumption)
end _root_.GlobalTheory.T
