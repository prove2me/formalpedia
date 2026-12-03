-- Prove2me | Definitions.hex_01.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeLEqToricSumNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeLEqToricSumNeZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:09:07.820146+00:00
-- url     : https://prove2.me/theorems/018eb712-3055-5f1e-bd36-10991738b66c
-- title:
--   Exists Hecke LEq Toric Sum Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Hecke LEq Toric Sum Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHeckeLEqToricSumNeZero.lean

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricPropertiesAllOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
namespace GlobalTheory.ToricValue
end GlobalTheory.ToricValue


