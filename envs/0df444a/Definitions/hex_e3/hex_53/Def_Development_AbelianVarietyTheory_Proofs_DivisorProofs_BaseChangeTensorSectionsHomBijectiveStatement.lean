-- Prove2me | Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTensorSectionsHomBijectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTensorSectionsHomBijectiveStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:39:13.232381+00:00
-- url     : https://prove2.me/theorems/e3536417-47ee-5632-8750-1d98b9d88905
-- title:
--   Base Change Tensor Sections Hom Bijective Statement
-- statement:
--   Definitions and structural lemmas for Base Change Tensor Sections Hom Bijective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeTensorSectionsHomBijectiveStatement.lean

import Mathlib
import Definitions.hex_cb.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTensorSectionsHomBijective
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


