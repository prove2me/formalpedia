-- Prove2me | Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSumOfInputs
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSumOfInputs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:57:19.579336+00:00
-- url     : https://prove2.me/theorems/1be11558-0576-58f6-afd0-c741801326f0
-- title:
--   Tame Sum Of Inputs
-- statement:
--   Definitions and structural lemmas for Tame Sum Of Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameSumOfInputs.lean

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_c3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedAwayStatement
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TypeLeaf
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
end GlobalTheory.TypeLeaf


