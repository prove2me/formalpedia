-- Prove2me | Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsPowerDecompositionOfRootOfUnity
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsPowerDecompositionOfRootOfUnity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:43:10.504471+00:00
-- url     : https://prove2.me/theorems/78bd0cf6-dfa6-44fd-b5ca-6df36c12073f
-- title:
--   Exists Power Decomposition Of Root Of Unity
-- statement:
--   Definitions and structural lemmas for Exists Power Decomposition Of Root Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsPowerDecompositionOfRootOfUnity.lean

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et
namespace UpperTheory.LineDecomposition
variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
def NN (T : TC A D) (X : Finset D) : Submodule A D :=
  Submodule.span A {y | ∃ x ∈ X, ∃ j : ℕ, y = T.s ^ j * x}
end UpperTheory.LineDecomposition
end


