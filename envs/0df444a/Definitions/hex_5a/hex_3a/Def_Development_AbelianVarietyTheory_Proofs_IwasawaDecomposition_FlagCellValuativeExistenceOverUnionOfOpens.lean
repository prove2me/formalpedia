-- Prove2me | Definitions.hex_5a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellValuativeExistenceOverUnionOfOpens
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellValuativeExistenceOverUnionOfOpens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:45:04.880478+00:00
-- url     : https://prove2.me/theorems/5a3a12cd-bebb-5c50-bf02-e9412aa328d1
-- title:
--   Flag Cell Valuative Existence Over Union Of Opens
-- statement:
--   Definitions and structural lemmas for Flag Cell Valuative Existence Over Union Of Opens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagCellValuativeExistenceOverUnionOfOpens.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_10.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinatesStatement
import Definitions.hex_d7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralFlagCellOfValuedFieldStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellPointEqOfTriangularFramesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.FlagEmb.Valu
end GlobalTheory.FlagEmb.Valu


