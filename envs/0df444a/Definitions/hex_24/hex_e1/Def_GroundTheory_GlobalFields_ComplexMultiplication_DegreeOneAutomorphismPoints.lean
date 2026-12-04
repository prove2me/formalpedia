-- Prove2me | Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:40:08.676154+00:00
-- url     : https://prove2.me/theorems/24e1791d-0423-52b0-a682-4fcb4ea4ffdc
-- title:
--   Degree One Automorphism Points
-- statement:
--   Definitions and structural lemmas for Degree One Automorphism Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismPoints.lean

import Mathlib
import Definitions.hex_c4.hex_fb.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphism
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
universe u
section AlgClosed
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {A B : WeierstrassCurve F}
  [A.IsElliptic] [B.IsElliptic]
end AlgClosed
section BaseChange
variable {F : Type u} [Field F] {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [DecidableEq Ω]
end BaseChange
end GroundTheory.Global


