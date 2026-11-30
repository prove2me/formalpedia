-- Prove2me | Definitions.hex_7a.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusPin
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusPin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:26:31.630453+00:00
-- url     : https://prove2.me/theorems/7ac08995-f8fd-4ba0-a21d-448d0152166e
-- title:
--   Torus Pin
-- statement:
--   Definitions and structural lemmas for Torus Pin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/TorusPin.lean

import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def TorusPins {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom} (W : UnfAt U k x) (Wu : UnitAt W)
    (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1) (L : (Fin W.g → ℂ) →ₗ[ℂ] ReciprocityTheory.ChartRestriction.G.I2.Vsp A.T.dim) : Prop :=
  (∀ a, A.φ ((W.φ k a : (U.X k).Λ) : Fin r → E) = L (star (W.Pm a))) ∧
  (∀ z z', ReciprocityTheory.ChartRestriction.G.I2.Hf (L z) (L z') = star (hermForm Wu.Hm (star z) (star z'))) ∧
  (∀ z, A.s (fun _ => L z) = star (Wu.θ (star z))) ∧
  (∀ a, ((A.T.eps (A.φ ((W.φ k a : (U.X k).Λ) : Fin r → E)) : ℤ) : ℂ) = Wu.χl (W.Pm a))
end ReciprocityTheory.ChartRestriction.G.PullbackSections


