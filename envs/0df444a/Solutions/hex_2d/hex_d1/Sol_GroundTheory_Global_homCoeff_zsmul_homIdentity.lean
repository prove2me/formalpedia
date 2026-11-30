-- Prove2me | solution 1 for GroundTheory.Global.homCoeff_zsmul_homIdentity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:18:52.097275+00:00
-- url     : https://prove2.me/submissions/a865b51c-3e23-4dcf-a3c0-62712a17cd4e

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Theorems.hex_8f.hex_78.Thm_GroundTheory_Global_invCoeff_invariantDifferential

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
theorem _root_.solution (n : ℤ) : homCoeff E E (n • homIdentity E) = n := by
  rw [map_zsmul]
  show n • invCoeff E (invariantDifferential E) = _
  rw [invCoeff_invariantDifferential, zsmul_one]
end GroundTheory.Global
