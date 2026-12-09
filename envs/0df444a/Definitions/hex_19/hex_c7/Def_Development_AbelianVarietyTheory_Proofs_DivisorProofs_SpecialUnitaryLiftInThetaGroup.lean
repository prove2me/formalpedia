-- Prove2me | Definitions.hex_19.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:48:50.178062+00:00
-- url     : https://prove2.me/theorems/19c71114-ecc6-554a-80f2-59eb908d2045
-- title:
--   Special Unitary Lift In Theta Group
-- statement:
--   Definitions and structural lemmas for Special Unitary Lift In Theta Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryLiftInThetaGroup.lean

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.MassLift
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain
open scoped Matrix
end GlobalTheory.MassLift


