-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.homDeg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:01.332678+00:00
-- url     : https://prove2.me/submissions/04248e33-9498-41f0-9a87-eac7b524cbad

import Mathlib
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {Q : isogHom E E'} (hQ : Q ≠ 0) : 0 < homDeg Q := by
  rw [homDeg, dif_neg hQ]
  exact_mod_cast (isogOfHom Q hQ).degree_pos
end GroundTheory.Arith.Abelian
