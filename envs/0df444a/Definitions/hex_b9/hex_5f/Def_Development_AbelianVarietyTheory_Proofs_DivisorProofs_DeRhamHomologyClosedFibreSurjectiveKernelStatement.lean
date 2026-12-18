-- Prove2me | Definitions.hex_b9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHomologyClosedFibreSurjectiveKernelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHomologyClosedFibreSurjectiveKernelStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:16:05.95332+00:00
-- url     : https://prove2.me/theorems/b95f883a-9fcc-53ea-bfea-7b21840f2192
-- title:
--   De Rham Homology Closed Fibre Surjective Kernel Statement
-- statement:
--   Definitions and structural lemmas for De Rham Homology Closed Fibre Surjective Kernel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHomologyClosedFibreSurjectiveKernelStatement.lean

import Mathlib
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHomologyClosedFibreSurjectiveKernel
import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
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
open GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Functor.grpObjObj


