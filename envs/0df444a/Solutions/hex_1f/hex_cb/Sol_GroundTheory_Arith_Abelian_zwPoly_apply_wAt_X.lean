-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.zwPoly_apply_wAt_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:27:41.666508+00:00
-- url     : https://prove2.me/submissions/ab1b0fe2-b447-45a9-852b-795db9824c75

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Theorems.hex_f0.hex_0c.Thm_GroundTheory_Arith_Abelian_map_C_algHom
import Theorems.hex_b6.hex_fa.Thm_GroundTheory_Arith_Abelian_map_zwPoly
import Theorems.hex_ea.hex_71.Thm_GroundTheory_Arith_Abelian_zwPoly_wAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {T : Type*} [CommRing T] [Algebra R T] (ψ : MvPowerSeries (Fin 2) R →ₐ[R] T)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (i : Fin 2) :
    zwPoly (W.map (algebraMap R T)) (ψ (MvPowerSeries.X i)) (ψ (wAt W (MvPowerSeries.X i))) = 0 := by
  have := congrArg (ψ : MvPowerSeries (Fin 2) R →+* T)
    (zwPoly_wAt W (MvPowerSeries.constantCoeff_X (R := R) i))
  rwa [map_zwPoly, map_zero, map_C_algHom] at this
end GroundTheory.Arith.Abelian
