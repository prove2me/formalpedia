-- Prove2me | Definitions.hex_ee.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverFiniteGroupQuotientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverFiniteGroupQuotientStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:27:57.491455+00:00
-- url     : https://prove2.me/theorems/ee83b122-0e10-5943-b0df-1b828799fc7a
-- title:
--   Is Proj Over Finite Group Quotient Statement
-- statement:
--   Definitions and structural lemmas for Is Proj Over Finite Group Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsProjOverFiniteGroupQuotientStatement.lean

import Mathlib
import Definitions.hex_a0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverFiniteGroupQuotient
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise


