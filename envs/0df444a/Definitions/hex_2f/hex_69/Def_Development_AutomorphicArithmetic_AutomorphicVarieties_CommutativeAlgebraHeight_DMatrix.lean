-- Prove2me | Definitions.hex_2f.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DMatrix
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DMatrix
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:24.15716+00:00
-- url     : https://prove2.me/theorems/2f69f66b-3180-413d-b65c-1b565fdee822
-- title:
--   DMatrix
-- statement:
--   Definitions and structural lemmas for DMatrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DMatrix.lean

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Localization.FractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
section SlopeTestRemainingChoices
variable {n : ℕ} {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : ∀ (S : Type) [CommRing S] [Algebra k S], Matrix ι ι S →* S)
  (nat : ∀ (S T : Type) [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] (f : S →ₐ[k] T) (M : Matrix ι ι S),
    F T (M.map f) = f (F S M))
  (hom : ∀ (S : Type) [CommRing S] [Algebra k S] (b : S) (M : Matrix ι ι S), F S (b • M) = b ^ n * F S M)
end SlopeTestRemainingChoices


