-- Prove2me | Definitions.hex_fd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointFactorIntegralSubalgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointFactorIntegralSubalgebra
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T06:56:21.153476+00:00
-- url     : https://prove2.me/theorems/fd556c32-006f-5055-b2e6-35e0d0315c47
-- title:
--   Point Factor Integral Subalgebra
-- statement:
--   Definitions and structural lemmas for Point Factor Integral Subalgebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointFactorIntegralSubalgebra.lean

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_d3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


