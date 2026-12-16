-- Prove2me | Definitions.hex_a7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinatePolynomialBound
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinatePolynomialBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:45:02.909979+00:00
-- url     : https://prove2.me/theorems/a78d5ae7-d9e6-5994-99c0-e0c0184c9e1b
-- title:
--   Horizontal Coordinate Polynomial Bound
-- statement:
--   Definitions and structural lemmas for Horizontal Coordinate Polynomial Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalCoordinatePolynomialBound.lean

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
namespace GlobalTheory.ShFam.Hor.PolyBd
section Gen
variable {P : Type} {A : P → ℝ}
def PB (A : P → ℝ) (f : P → ℂ) : Prop := ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ p, ‖f p‖ ≤ C * A p ^ k
end Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Di : Datum H}
end GlobalTheory.ShFam.Hor.PolyBd


