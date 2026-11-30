-- Prove2me | solution 1 for GroundTheory.Global.isogenyPullback_invariantDifferential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:11:11.937136+00:00
-- url     : https://prove2.me/submissions/e9db03b1-8aa7-4b59-bd0b-1cb17107bfc5

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Theorems.hex_42.hex_78.Thm_GroundTheory_Global_kpush_omegaAt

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
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') :
    isogenyPullback φ (invariantDifferential E') = omegaAt E' φ.1 := by
  rw [isogenyPullback, invariantDifferential, kpush_omegaAt, φ.map_comap_genericPoint]
end GroundTheory.Global
