-- Prove2me | Definitions.hex_37.hex_81.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:48:09.172895+00:00
-- url     : https://prove2.me/theorems/37810ba3-fed8-4446-8ec4-590e4c3b1617
-- title:
--   Single Facts
-- statement:
--   Definitions and structural lemmas for Single Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/SingleFacts.lean

import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_17.hex_80.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_TwistLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix NumberField Formalism.BasicNotions Formalism.HN
namespace Formalism.L2.Geo.Def.G1
section Line
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
section Single
variable {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
  [DecidableEq ι]
end Single
end Line
end Formalism.L2.Geo.Def.G1


