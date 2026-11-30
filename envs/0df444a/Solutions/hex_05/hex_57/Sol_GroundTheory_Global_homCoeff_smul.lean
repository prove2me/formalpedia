-- Prove2me | solution 1 for GroundTheory.Global.homCoeff_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:47.763446+00:00
-- url     : https://prove2.me/submissions/c68f17e4-58df-4d6c-bcb3-f32c20fd0980

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential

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
omit [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (Q : isogHom E E') : homCoeff E E' Q • invariantDifferential E = omegaAt E' Q.1 :=
  invCoeff_smul E _
end GroundTheory.Global
