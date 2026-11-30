-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mulPullback_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:49.20017+00:00
-- url     : https://prove2.me/submissions/ca6da85c-f34e-4473-b84e-d850f4890176

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
omit [DecidableEq F] [IsAlgClosed F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {m n : ℤ} (h : m = n) (hm : m ≠ 0) (hn : n ≠ 0) :
    mulPullback W m hm = mulPullback W n hn := by
  subst h
  rfl
end GroundTheory.Arith.Abelian
