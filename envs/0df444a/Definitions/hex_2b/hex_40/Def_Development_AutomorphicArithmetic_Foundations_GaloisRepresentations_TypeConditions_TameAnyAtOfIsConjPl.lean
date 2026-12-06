-- Prove2me | Definitions.hex_2b.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TameAnyAtOfIsConjPl
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TameAnyAtOfIsConjPl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:58:59.963454+00:00
-- url     : https://prove2.me/theorems/2b40630b-682c-56c4-aac1-ceefa536378f
-- title:
--   Tame Any At Of Is Conj Pl
-- statement:
--   Definitions and structural lemmas for Tame Any At Of Is Conj Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TameAnyAtOfIsConjPl.lean

import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_1e.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CardRootsBar
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_2d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharpolyEq
import Definitions.hex_5a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlace
import Definitions.hex_07.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDense
import Definitions.hex_05.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IneAway
open GlobalTheory.TypeLeaf
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
end GlobalTheory.IneAway
namespace GlobalTheory.TypeLeaf
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels
end GlobalTheory.TypeLeaf
namespace GlobalTheory.TypeLeaf.ConjPlace
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open scoped Pointwise
end GlobalTheory.TypeLeaf.ConjPlace
namespace GlobalTheory.AdmTame
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
end GlobalTheory.AdmTame


