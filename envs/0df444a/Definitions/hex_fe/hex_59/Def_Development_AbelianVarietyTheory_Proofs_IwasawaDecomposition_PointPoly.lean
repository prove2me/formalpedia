-- Prove2me | Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:45.632786+00:00
-- url     : https://prove2.me/theorems/fe590c13-b2e0-5ddb-8a76-23976462fce9
-- title:
--   Point Poly
-- statement:
--   Definitions and structural lemmas for Point Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointPoly.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.LieBase
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open Classical in

def pointPoly (H : Host E) (Dw : Datum H) : MvPolynomial ((E →+* ℂ) × ℕ) ℝ :=
  ∏ τ : GlobalTheory.AllWt.Psi H, (C ((-1 : ℝ) ^ Dw.mult τ.1) * X (τ.1, Dw.mult τ.1)) ^ (Dw.p + Dw.q - Dw.mult τ.1)
end GlobalTheory.LieBase


