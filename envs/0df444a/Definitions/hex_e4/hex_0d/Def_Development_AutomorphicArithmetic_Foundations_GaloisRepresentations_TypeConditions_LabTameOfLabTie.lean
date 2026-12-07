-- Prove2me | Definitions.hex_e4.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_LabTameOfLabTie
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_LabTameOfLabTie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:26:45.004935+00:00
-- url     : https://prove2.me/theorems/e40d42d1-a3ab-598a-a545-97dcc9627885
-- title:
--   Lab Tame Of Lab Tie
-- statement:
--   Definitions and structural lemmas for Lab Tame Of Lab Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/LabTameOfLabTie.lean

import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Definitions.hex_33.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolCoeffZero
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
namespace GlobalTheory.LabLaws
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
end GlobalTheory.LabLaws


