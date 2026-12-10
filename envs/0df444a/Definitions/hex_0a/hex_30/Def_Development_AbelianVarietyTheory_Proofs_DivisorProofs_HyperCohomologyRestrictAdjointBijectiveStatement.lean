-- Prove2me | Definitions.hex_0a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperCohomologyRestrictAdjointBijectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperCohomologyRestrictAdjointBijectiveStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T06:16:38.860631+00:00
-- url     : https://prove2.me/theorems/0a30a6c3-b735-5c23-8f13-e6f5ea7fa684
-- title:
--   Hyper Cohomology Restrict Adjoint Bijective Statement
-- statement:
--   Definitions and structural lemmas for Hyper Cohomology Restrict Adjoint Bijective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperCohomologyRestrictAdjointBijectiveStatement.lean

import Mathlib
import Definitions.hex_a1.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperCohomologyRestrictAdjointBijective
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory


