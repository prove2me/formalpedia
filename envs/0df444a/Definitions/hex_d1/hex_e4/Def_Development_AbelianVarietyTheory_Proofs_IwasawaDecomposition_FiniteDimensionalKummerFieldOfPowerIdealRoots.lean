-- Prove2me | Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRoots
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRoots
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:54:23.502587+00:00
-- url     : https://prove2.me/theorems/d1e49817-a3e2-5ef2-8d15-dd5d4a4d7e6f
-- title:
--   Finite Dimensional Kummer Field Of Power Ideal Roots
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Kummer Field Of Power Ideal Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalKummerFieldOfPowerIdealRoots.lean

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.FieldsEx
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.Mem.FieldsEx
end


