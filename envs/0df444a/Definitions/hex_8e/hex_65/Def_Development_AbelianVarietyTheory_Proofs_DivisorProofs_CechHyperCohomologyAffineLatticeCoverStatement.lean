-- Prove2me | Definitions.hex_8e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechHyperCohomologyAffineLatticeCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechHyperCohomologyAffineLatticeCoverStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T10:00:27.941625+00:00
-- url     : https://prove2.me/theorems/8e65d3d5-186e-5a83-985f-d426ee4d2c48
-- title:
--   Cech Hyper Cohomology Affine Lattice Cover Statement
-- statement:
--   Definitions and structural lemmas for Cech Hyper Cohomology Affine Lattice Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechHyperCohomologyAffineLatticeCoverStatement.lean

import Mathlib
import Definitions.hex_15.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechHyperCohomologyAffineLatticeCover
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


