-- Prove2me | Definitions.hex_af.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_Semichar
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_Semichar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:31:03.139164+00:00
-- url     : https://prove2.me/theorems/afd74cbe-4d09-5005-a045-b2a2ff4fe48c
-- title:
--   Semichar
-- statement:
--   Definitions and structural lemmas for Semichar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/Semichar.lean

import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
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
def PPSemicharSt : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), IsUnf U →
    ∀ (k : U.Comp) (x : (U.X k).dom) (W : UnfAt U k x) (Wu : UnitAt W),
      (∀ τ' i', ‖dmin (U.X k).Gm x.1 τ' i'‖ = 1) →
      ∀ a, Wu.χl (W.Pm a) = (-1 : ℂ) ^ ((W.F.Di (W.ik k)).EF a (H.w0 • a))
end ReciprocityTheory.ChartRestriction.G.PullbackSections


