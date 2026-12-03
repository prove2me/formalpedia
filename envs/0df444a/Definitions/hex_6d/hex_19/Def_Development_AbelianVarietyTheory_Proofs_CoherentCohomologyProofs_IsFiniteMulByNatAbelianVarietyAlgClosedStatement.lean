-- Prove2me | Definitions.hex_6d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteMulByNatAbelianVarietyAlgClosedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteMulByNatAbelianVarietyAlgClosedStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:01:53.522406+00:00
-- url     : https://prove2.me/theorems/6d192d46-b41a-5d85-8c5e-e5061cbd07b7
-- title:
--   Is Finite Mul By Nat Abelian Variety Alg Closed Statement
-- statement:
--   Definitions and structural lemmas for Is Finite Mul By Nat Abelian Variety Alg Closed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteMulByNatAbelianVarietyAlgClosedStatement.lean

import Mathlib
import Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteMulByNatAbelianVarietyAlgClosed
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_20.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__DimEqZero_40b4adf5f58b53e3
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw


