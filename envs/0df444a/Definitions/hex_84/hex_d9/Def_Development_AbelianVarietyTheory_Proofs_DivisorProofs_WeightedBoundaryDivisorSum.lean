-- Prove2me | Definitions.hex_84.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:17:33.6816+00:00
-- url     : https://prove2.me/theorems/84d96833-8b10-5c06-a4e9-a216d304eda9
-- title:
--   Weighted Boundary Divisor Sum
-- statement:
--   Definitions and structural lemmas for Weighted Boundary Divisor Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedBoundaryDivisorSum.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
namespace GlobalTheory.RootWeight
end GlobalTheory.RootWeight


