-- Prove2me | Definitions.hex_30.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsotropicEnumerationSurjectiveLocalRingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsotropicEnumerationSurjectiveLocalRingStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:36.723418+00:00
-- url     : https://prove2.me/theorems/30433ec9-9a8e-54e2-99c7-b7cb58954f6c
-- title:
--   Isotropic Enumeration Surjective Local Ring Statement
-- statement:
--   Definitions and structural lemmas for Isotropic Enumeration Surjective Local Ring Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsotropicEnumerationSurjectiveLocalRingStatement.lean

import Mathlib
import Definitions.hex_b9.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsotropicEnumerationSurjectiveLocalRing
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory


