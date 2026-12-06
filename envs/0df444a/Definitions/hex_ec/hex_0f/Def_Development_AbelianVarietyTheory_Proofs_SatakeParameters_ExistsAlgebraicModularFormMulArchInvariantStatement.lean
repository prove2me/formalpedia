-- Prove2me | Definitions.hex_ec.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicModularFormMulArchInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicModularFormMulArchInvariantStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T17:50:13.525483+00:00
-- url     : https://prove2.me/theorems/ec0f196c-f005-5a7f-b99a-a42b4f844599
-- title:
--   Exists Algebraic Modular Form Mul Arch Invariant Statement
-- statement:
--   Definitions and structural lemmas for Exists Algebraic Modular Form Mul Arch Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAlgebraicModularFormMulArchInvariantStatement.lean

import Mathlib
import Definitions.hex_a3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicModularFormMulArchInvariant
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.CuspRep GlobalTheory.PRep


