-- Prove2me | Definitions.hex_b8.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_AlternantEvaluation_SchurJacobiTrudiOfAlternating
-- name    : Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_AlternantEvaluation_SchurJacobiTrudiOfAlternating
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:06.06918+00:00
-- url     : https://prove2.me/theorems/b8326798-a005-5d85-9fc8-09df390e0d62
-- title:
--   Schur Jacobi Trudi Of Alternating
-- statement:
--   Definitions and structural lemmas for Schur Jacobi Trudi Of Alternating, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical AddMonoidAlgebra
namespace PositivityTheory.RgJS
namespace SchurJacobiTrudiEvaluation
variable {m : ℕ}
def hL (m p : ℕ) : LaurentRing m := ∑ k ∈ Finset.Nat.antidiagonalTuple m p, monomial (fun i => (k i : ℤ))
def hLZ (m : ℕ) (z : ℤ) : LaurentRing m := if z < 0 then 0 else hL m z.toNat
def jL (m : ℕ) (l : Fin m → ℕ) : LaurentRing m := (Matrix.of fun i j : Fin m => hLZ m ((l j : ℤ) - j + i)).det
end SchurJacobiTrudiEvaluation
end PositivityTheory.RgJS


