-- Prove2me | Definitions.hex_66.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothBaseAndNormalCoordinateRing
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothBaseAndNormalCoordinateRing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:29:11.845699+00:00
-- url     : https://prove2.me/theorems/66b64c61-7e9a-5300-b89b-7ec8deaf8962
-- title:
--   Smooth Base And Normal Coordinate Ring
-- statement:
--   Definitions and structural lemmas for Smooth Base And Normal Coordinate Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothBaseAndNormalCoordinateRing.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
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


