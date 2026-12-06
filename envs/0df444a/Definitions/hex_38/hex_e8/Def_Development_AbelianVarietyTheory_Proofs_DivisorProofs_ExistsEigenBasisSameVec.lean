-- Prove2me | Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenBasisSameVec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenBasisSameVec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:40:27.481592+00:00
-- url     : https://prove2.me/theorems/38e85d16-2f26-575b-bc1c-f0dfdff5b06b
-- title:
--   Exists Eigen Basis Same Vec
-- statement:
--   Definitions and structural lemmas for Exists Eigen Basis Same Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenBasisSameVec.lean

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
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
namespace GlobalTheory.BdryUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.BdryUnit


