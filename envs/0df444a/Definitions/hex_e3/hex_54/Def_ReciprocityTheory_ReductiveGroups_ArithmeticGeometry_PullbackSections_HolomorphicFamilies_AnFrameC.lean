-- Prove2me | Definitions.hex_e3.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameC
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:21.887915+00:00
-- url     : https://prove2.me/theorems/e354638d-af9b-5c1b-acb0-f5684d4c96a8
-- title:
--   An Frame C
-- statement:
--   Definitions and structural lemmas for An Frame C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/AnFrameC.lean

import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj
section Form
variable {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ)
def rho (z l : Fin g → ℂ) : ℝ := Real.pi * (hermForm Hm z l).re + Real.pi / 2 * (hermForm Hm l l).re
def lam2 (x y l m : Fin g → ℂ) : ℝ := rho Hm (x + y) (l + m) - rho Hm x l - rho Hm y m
end Form
section Compat
variable {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def tyAct (ty : Fin g → (E →+* ℂ)) (a : 𝓞 E) (z : Fin g → ℂ) : Fin g → ℂ := fun i => ty i (a : E) * z i
variable {H : Host E} (D : Datum H) (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ))
end Compat
section Frame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
abbrev tyW {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom} (W : UnfAt U k x) : Fin W.g → (E →+* ℂ) :=
  fun j => relab c σ (W.e j).1
end Frame
end ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC


