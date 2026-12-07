-- Prove2me | Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:34:51.556824+00:00
-- url     : https://prove2.me/theorems/a12c1803-454c-5ea3-a507-01ad04d46676
-- title:
--   Mem W1 Iff Pattern
-- statement:
--   Definitions and structural lemmas for Mem W1 Iff Pattern, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/EpsilonEtaMatrices/MemW1IffPattern.lean

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_e5.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_DdSumZero
import Definitions.hex_09.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_TyCard
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
section SlopeTestRemainingChoices
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n : ℕ}
def Pat (s t : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) (DD X g)) : Prop :=
  ∀ i j, (Z i j).ep' = 0 ∧ (Z i j).eta = 0 ∧ (s i = t j → (Z i j).ep = 0) ∧ (s i ≠ t j → (Z i j).a = 0)
end SlopeTestRemainingChoices


