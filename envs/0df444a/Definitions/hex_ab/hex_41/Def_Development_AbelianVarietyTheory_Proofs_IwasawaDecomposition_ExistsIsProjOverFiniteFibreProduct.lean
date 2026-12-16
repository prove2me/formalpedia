-- Prove2me | Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsProjOverFiniteFibreProduct
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsProjOverFiniteFibreProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:27:20.559549+00:00
-- url     : https://prove2.me/theorems/ab41e055-ebad-5117-a84a-10b32728a0f0
-- title:
--   Exists Is Proj Over Finite Fibre Product
-- statement:
--   Definitions and structural lemmas for Exists Is Proj Over Finite Fibre Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsProjOverFiniteFibreProduct.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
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
namespace GlobalTheory.ProjFinProd
end GlobalTheory.ProjFinProd


