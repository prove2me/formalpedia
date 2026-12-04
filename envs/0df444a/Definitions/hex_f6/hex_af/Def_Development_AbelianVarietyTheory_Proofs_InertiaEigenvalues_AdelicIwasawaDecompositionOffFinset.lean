-- Prove2me | Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:50:45.465459+00:00
-- url     : https://prove2.me/theorems/f6af88a4-2fa7-5b7d-8d99-8baaff620cbe
-- title:
--   Adelic Iwasawa Decomposition Off Finset
-- statement:
--   Definitions and structural lemmas for Adelic Iwasawa Decomposition Off Finset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicIwasawaDecompositionOffFinset.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
namespace GlobalTheory.CellDec
open Filter
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end GlobalTheory.CellDec
noncomputable section
namespace GlobalTheory.CellDec
open Filter
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
section
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end
end GlobalTheory.CellDec
noncomputable section
namespace GlobalTheory.CellDec
open Filter
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end GlobalTheory.CellDec


