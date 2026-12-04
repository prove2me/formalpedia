-- Prove2me | solution 1 for GroundTheory.Global.xOf_pointMapRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:39.891823+00:00
-- url     : https://prove2.me/submissions/66e36266-3e87-47b5-b90e-40a41006bbad

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Theorems.hex_40.hex_d8.Thm_GroundTheory_Global_pointMapRing_some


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
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable {F : Type*} [Field F] [DecidableEq F]
variable {L : Type*} [Field L] [DecidableEq L]
namespace GroundTheory.Global
theorem _root_.solution (f : F →+* L) (V : WeierstrassCurve F) (P : V.toAffine.Point) :
    xOf (V.map f) (pointMapRing f V P) = f (xOf V P) := by
  rcases P with _ | ⟨x, y, h⟩
  · show (0 : L) = f 0; rw [map_zero]
  · obtain ⟨h', e⟩ := pointMapRing_some f V h
    rw [e]; rfl
end GroundTheory.Global
