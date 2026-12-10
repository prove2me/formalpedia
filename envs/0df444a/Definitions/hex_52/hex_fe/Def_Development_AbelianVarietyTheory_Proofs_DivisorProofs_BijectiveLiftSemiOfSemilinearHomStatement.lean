-- Prove2me | Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLiftSemiOfSemilinearHomStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLiftSemiOfSemilinearHomStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:31:54.960208+00:00
-- url     : https://prove2.me/theorems/52feb2e1-26b7-50fe-9e2a-99873b4285f2
-- title:
--   Bijective Lift Semi Of Semilinear Hom Statement
-- statement:
--   Definitions and structural lemmas for Bijective Lift Semi Of Semilinear Hom Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLiftSemiOfSemilinearHomStatement.lean

import Mathlib
import Definitions.hex_0b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLiftSemiOfSemilinearHom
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


