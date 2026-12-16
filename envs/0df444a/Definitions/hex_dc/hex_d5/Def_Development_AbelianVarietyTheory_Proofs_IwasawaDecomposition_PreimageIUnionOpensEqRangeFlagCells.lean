-- Prove2me | Definitions.hex_dc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageIUnionOpensEqRangeFlagCells
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageIUnionOpensEqRangeFlagCells
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:34:37.498571+00:00
-- url     : https://prove2.me/theorems/dcd533b6-dd15-592d-a489-295b40d4946a
-- title:
--   Preimage IUnion Opens Eq Range Flag Cells
-- statement:
--   Definitions and structural lemmas for Preimage IUnion Opens Eq Range Flag Cells, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreimageIUnionOpensEqRangeFlagCells.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_9d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageOpensEqRangeOfValuative
import Definitions.hex_bc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellValuativeExistenceOverUnionOfOpensStatement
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
namespace GlobalTheory.FlagEmb
end GlobalTheory.FlagEmb


