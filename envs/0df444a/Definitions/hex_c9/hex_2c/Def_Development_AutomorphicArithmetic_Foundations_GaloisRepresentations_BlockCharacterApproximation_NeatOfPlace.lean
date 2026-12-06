-- Prove2me | Definitions.hex_c9.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BlockCharacterApproximation_NeatOfPlace
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BlockCharacterApproximation_NeatOfPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:20:33.838137+00:00
-- url     : https://prove2.me/theorems/c92c9c84-7ac2-5b10-ae65-c4e060466151
-- title:
--   Neat Of Place
-- statement:
--   Definitions and structural lemmas for Neat Of Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BlockCharacterApproximation/NeatOfPlace.lean

import Mathlib
import Definitions.hex_45.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BlockCharacterApproximation_OfVecFixedIff
import Definitions.hex_7b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantZmodLift
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsOfFinOrderOfCompactConjMemUnitaryRationalPointStatement
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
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
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.PRep
open UpperTheory.Gal.CharacterCongruences


