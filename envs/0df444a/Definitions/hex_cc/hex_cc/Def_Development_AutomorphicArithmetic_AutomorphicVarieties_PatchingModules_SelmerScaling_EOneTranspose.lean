-- Prove2me | Definitions.hex_cc.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EOneTranspose
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EOneTranspose
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:58:05.384009+00:00
-- url     : https://prove2.me/theorems/cccc09a8-9e05-546f-b1b8-0c6cf52b2281
-- title:
--   EOne Transpose
-- statement:
--   Definitions and structural lemmas for EOne Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/EOneTranspose.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
section SlopeTestRemainingChoices
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n : ℕ}
def eOne (X : Type) [CommRing X] [Algebra A X] (j : Fin g) (M : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) (DD X g) := DD.epM (Pi.single j (M.map (algebraMap A X)))
end SlopeTestRemainingChoices
section Conj
variable {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} {x : NP F n} (k : Kap x) (X : Type) [CommRing X] [Algebra x.A X]
end Conj
end UpperTheory.V.Pa


