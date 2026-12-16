-- Prove2me | Definitions.hex_08.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantSectionUnitIntegralFramesDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantSectionUnitIntegralFramesDvr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:31:38.90839+00:00
-- url     : https://prove2.me/theorems/08a98531-fc03-5b39-bad1-14c0bf366c5d
-- title:
--   Determinant Section Unit Integral Frames Dvr
-- statement:
--   Definitions and structural lemmas for Determinant Section Unit Integral Frames Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantSectionUnitIntegralFramesDvr.lean

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenBasisSameVec
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryExtensionIndependentOfModel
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
namespace GlobalTheory.DetLine.DvrUnit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H}
  {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {O' : Type} [CommRing O'] {β' : O' →+* c.F}
  {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
end GlobalTheory.DetLine.DvrUnit


