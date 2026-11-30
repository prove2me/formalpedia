-- Prove2me | Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:54:49.050972+00:00
-- url     : https://prove2.me/theorems/afaa2ab4-92e3-520c-8dd4-f443db13c5e8
-- title:
--   Isogeny Ramification
-- statement:
--   Definitions and structural lemmas for Isogeny Ramification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace Isogeny
end Isogeny
section Poly
variable (E)
end Poly
section Mul
variable (E)
end Mul
section Dvd
namespace Isogeny
end Isogeny
end Dvd
section Degree
namespace Isogeny
end Isogeny
end Degree
end GroundTheory.Arith.Abelian


