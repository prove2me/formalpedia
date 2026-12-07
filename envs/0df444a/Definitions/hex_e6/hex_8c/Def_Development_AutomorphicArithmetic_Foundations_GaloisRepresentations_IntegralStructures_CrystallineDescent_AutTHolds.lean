-- Prove2me | Definitions.hex_e6.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_AutTHolds
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_AutTHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:11.256284+00:00
-- url     : https://prove2.me/theorems/e68c50e4-4e95-5292-980f-d7299d76f502
-- title:
--   Aut THolds
-- statement:
--   Definitions and structural lemmas for Aut THolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CrystallineDescent/AutTHolds.lean

import Mathlib
import Definitions.hex_1f.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_PatchOneAlt
import Definitions.hex_be.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLocalIntegralPointsMemOpenSubgroupDefiStatement
import Definitions.hex_4e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAll
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RealGal
open GlobalTheory.PRep Formalism.UG GlobalTheory.BCT


