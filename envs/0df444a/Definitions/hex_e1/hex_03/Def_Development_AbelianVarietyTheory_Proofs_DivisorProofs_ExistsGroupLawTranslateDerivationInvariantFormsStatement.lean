-- Prove2me | Definitions.hex_e1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupLawTranslateDerivationInvariantFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupLawTranslateDerivationInvariantFormsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:09:38.725922+00:00
-- url     : https://prove2.me/theorems/e1032902-80c3-5b1a-acca-6e41bc955963
-- title:
--   Exists Group Law Translate Derivation Invariant Forms Statement
-- statement:
--   Definitions and structural lemmas for Exists Group Law Translate Derivation Invariant Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGroupLawTranslateDerivationInvariantFormsStatement.lean

import Mathlib
import Definitions.hex_34.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupLawTranslateDerivationInvariantForms
import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedHomAlgebraMap
import Definitions.hex_e3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveSpMapOfSq
import Definitions.hex_a2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfDerHomEq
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


