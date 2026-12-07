-- Prove2me | Definitions.hex_7f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeNonzeroRecursionOfEigen
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeNonzeroRecursionOfEigen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:09:32.613483+00:00
-- url     : https://prove2.me/theorems/7f50389b-5657-50b6-a26e-504ed22a7b99
-- title:
--   Type Nonzero Recursion Of Eigen
-- statement:
--   Definitions and structural lemmas for Type Nonzero Recursion Of Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeNonzeroRecursionOfEigen.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OntoPartAtOfZeroOrInjAt
import Definitions.hex_3f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMemMultiplicitySpaceBaseLevel
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAdjointAtLiftEqLowestKTypeRestriction
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.TypeNZJoin
open Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.RecTie
end GlobalTheory.TypeNZJoin


