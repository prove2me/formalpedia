-- Prove2me | Definitions.hex_e8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperCohomologyFlatBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperCohomologyFlatBaseChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T16:57:27.102963+00:00
-- url     : https://prove2.me/theorems/e8603030-04b3-50a7-9e16-be18005b5b94
-- title:
--   Hyper Cohomology Flat Base Change
-- statement:
--   Definitions and structural lemmas for Hyper Cohomology Flat Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperCohomologyFlatBaseChange.lean

import Mathlib
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_8e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechHyperCohomologyAffineLatticeCoverStatement
import Definitions.hex_69.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAffineCoverInfClosed
import Definitions.hex_13.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHypercohomologyOneBaseChangeFlatBijectiveStatement
import Definitions.hex_d4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLiftSemiSecPull
import Definitions.hex_96.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestTail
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
namespace GlobalTheory.Div.HypFlatBaseChange
end GlobalTheory.Div.HypFlatBaseChange


