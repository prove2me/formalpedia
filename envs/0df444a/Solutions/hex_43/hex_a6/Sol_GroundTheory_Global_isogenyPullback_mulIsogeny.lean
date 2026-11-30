-- Prove2me | solution 1 for GroundTheory.Global.isogenyPullback_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:36:01.106129+00:00
-- url     : https://prove2.me/submissions/a704590e-d8af-4a37-ad6d-504ffab5bd62

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Theorems.hex_74.hex_ea.Thm_GroundTheory_Global_omegaAt_zsmul
import Theorems.hex_2f.hex_42.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
variable (E)
namespace GroundTheory.Global
theorem _root_.solution (n : ℤ) (hn : n ≠ 0) :
    isogenyPullback (mulIsogeny E n hn) (invariantDifferential E) =
      (n : E.toAffine.FunctionField) • invariantDifferential E := by
  rw [isogenyPullback_invariantDifferential]
  show omegaAt E (n • genericPoint E) = _
  rw [omegaAt_zsmul, Int.cast_smul_eq_zsmul]
  rfl
end GroundTheory.Global
