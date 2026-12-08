-- Prove2me | Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T05:55:41.491309+00:00
-- url     : https://prove2.me/theorems/f6ae424c-72c4-5711-964a-ffef44860857
-- title:
--   Det Div Zero
-- statement:
--   Definitions and structural lemmas for Det Div Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetDivZero.lean

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam
namespace GlobalTheory.FlagAmple
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
abbrev Step (Dw : Datum H) : Type := Σ τ : E →+* ℂ, {i : Fin (Dw.mult τ) // 0 < (i : ℕ)}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}
def detDiv (C : FlagCpt Z e) (τ : E →+* ℂ) (i : ℕ) : C.Y.Dv :=
  ∑ a : Fin (Dw.mult τ), if (a : ℕ) < i then C.gr τ a else 0
end GlobalTheory.FlagAmple


