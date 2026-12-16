-- Prove2me | Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellsGlueLocallyClosedPluckerProduct
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellsGlueLocallyClosedPluckerProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:10:56.502595+00:00
-- url     : https://prove2.me/theorems/83dd8ee0-8129-501e-8872-4a0c3d6814d9
-- title:
--   Flag Cells Glue Locally Closed Plucker Product
-- statement:
--   Definitions and structural lemmas for Flag Cells Glue Locally Closed Plucker Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagCellsGlueLocallyClosedPluckerProduct.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_66.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothBaseAndNormalCoordinateRing
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellIsClosedInLeadingMinorOpenStatement
import Definitions.hex_11.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImmersionOfClosedPieces
import Definitions.hex_d9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RangeInterCellOpenSubset
import Definitions.hex_81.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AppLESpMapFromSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)


