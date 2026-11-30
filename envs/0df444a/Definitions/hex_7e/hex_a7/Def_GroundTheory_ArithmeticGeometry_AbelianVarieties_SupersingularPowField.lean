-- Prove2me | Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:04:38.900279+00:00
-- url     : https://prove2.me/theorems/7ea70e69-efd9-5e64-b20c-849c1cc28a10
-- title:
--   Supersingular Pow Field
-- statement:
--   Definitions and structural lemmas for Supersingular Pow Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/SupersingularPowField.lean

import Mathlib
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [DecidableEq F] (E E' : WeierstrassCurve F) (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
noncomputable def powFieldPoints :
    AddSubgroup (E'.baseChange E.toAffine.FunctionField).toAffine.Point :=
  (Point.map (W' := E') (powField E p).val).range
variable {E E'} [E.IsElliptic] [E'.IsElliptic]
variable [IsAlgClosed F]
end GroundTheory.Arith.Abelian


