-- Prove2me | Definitions.hex_f1.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_StarClosure
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_StarClosure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:53:22.94679+00:00
-- url     : https://prove2.me/theorems/f183db03-fb32-5a9f-8991-d9a4ae6f2240
-- title:
--   Star Closure
-- statement:
--   Definitions and structural lemmas for Star Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/StarClosure.lean

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct
section
variable {l : ℕ} [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [Algebra ℤ_[l] O] (R : Type) [CommRing R]
  [Algebra O R] (n : ℕ)
end


