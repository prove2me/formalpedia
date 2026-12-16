-- Prove2me | Definitions.hex_36.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulHorizontalDetLieCoordinate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulHorizontalDetLieCoordinate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:41:21.918505+00:00
-- url     : https://prove2.me/theorems/365bd221-bb9d-58b4-a741-0e22eefc58fd
-- title:
--   Exists Const Mul Horizontal Det Lie Coordinate
-- statement:
--   Definitions and structural lemmas for Exists Const Mul Horizontal Det Lie Coordinate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstMulHorizontalDetLieCoordinate.lean

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHolFrames
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigFrameMatch
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H0NeBotOfHorizontalFunction
import Definitions.hex_e7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicOnProjectiveConst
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open Formalism.L2.Pj
namespace GlobalTheory.DetLine.HorConst
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β}
end GlobalTheory.DetLine.HorConst


