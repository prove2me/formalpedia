-- Prove2me | Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:16:22.419453+00:00
-- url     : https://prove2.me/theorems/a310f2f3-a94c-4a76-b116-9efddaac3e1d
-- title:
--   Formal Group Inverse
-- statement:
--   Definitions and structural lemmas for Formal Group Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
noncomputable section
section Neg
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)
end Neg
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
section Apply
variable {T : Type*} [CommRing T] [Algebra R T] (ψ : MvPowerSeries (Fin 2) R →ₐ[R] T)
end Apply
section Inverse
def invDen : PowerSeries R :=
  1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * formalW W
def invSeries : PowerSeries R :=
  -PowerSeries.X * MvPowerSeries.invOfUnit (invDen W) 1
end Inverse
end
end GroundTheory.Arith.Abelian


