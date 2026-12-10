-- Prove2me | Definitions.hex_13.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHypercohomologyOneBaseChangeFlatBijectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHypercohomologyOneBaseChangeFlatBijectiveStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T14:24:01.233727+00:00
-- url     : https://prove2.me/theorems/13c85420-0d54-5ae8-9143-24d6eb1fe0dc
-- title:
--   De Rham Hypercohomology One Base Change Flat Bijective Statement
-- statement:
--   Definitions and structural lemmas for De Rham Hypercohomology One Base Change Flat Bijective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHypercohomologyOneBaseChangeFlatBijectiveStatement.lean

import Mathlib
import Definitions.hex_6a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHypercohomologyOneBaseChangeFlatBijective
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


