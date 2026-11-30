-- Prove2me | Definitions.hex_f1.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhSection
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhSection
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:45.156556+00:00
-- url     : https://prove2.me/theorems/f1703b1b-f7db-5b58-9045-22d8726ab34e
-- title:
--   Hh Section
-- statement:
--   Definitions and structural lemmas for Hh Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/HhSection.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_95.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ContSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
section Good
variable {O X A S : Type} [CommRing O] [AddCommGroup X] [CommRing A] [Algebra O A] [TopologicalSpace S]
  {I : Ideal A} {W : WPres O X A}
def Good (I : Ideal A) (W : WPres O X A) (j : X) (f : S → A) : Prop :=
  AdicCont I f ∧ ∀ s, f s ∈ W.part j
end Good


