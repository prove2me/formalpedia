-- Prove2me | Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictStructureSheafAffineBasisPull1BijectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictStructureSheafAffineBasisPull1BijectiveStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:25:27.59035+00:00
-- url     : https://prove2.me/theorems/fd0da6d5-215a-584b-91e4-f38e279607a6
-- title:
--   Restrict Structure Sheaf Affine Basis Pull1 Bijective Statement
-- statement:
--   Definitions and structural lemmas for Restrict Structure Sheaf Affine Basis Pull1 Bijective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictStructureSheafAffineBasisPull1BijectiveStatement.lean

import Mathlib
import Definitions.hex_c1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictStructureSheafAffineBasisPull1Bijective
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensHomTmul
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory


